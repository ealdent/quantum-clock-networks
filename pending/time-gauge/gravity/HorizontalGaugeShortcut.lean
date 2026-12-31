import HorizontalGaugeObservations

/-! # A weak test requiring no moment estimates on the geometry

Each finite witness is bounded by one and has a bounded derivative
in the specific kinetic direction. Other derivatives need no bound
uniform in resolution. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic

namespace Observations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (d : Observations μ)

theorem two_steps {f : Ω → ℝ → ℝ → ℝ} {C : Ω → ℝ}
    (hc : Integrable C μ) (hf : ∀ z, Continuous fun a : ℝ × ℝ => f z a.1 a.2)
    (hm : ∀ j k, AEStronglyMeasurable (fun z => f z (d.low k z d.x) (d.atLevel j k z)) μ)
    (hb : ∀ j k, ∀ᵐ z ∂μ, ‖f z (d.low k z d.x) (d.atLevel j k z)‖ ≤ C z)
    (he : ∀ j k, ∫ z, f z (d.low k z d.x) (d.atLevel j k z) ∂μ = 0) :
    (∫ z, f z (d.target z) (clip (d.target z)) ∂μ) = 0 ∧
      Integrable (fun z => f z (d.target z) (clip (d.target z))) μ := by
  let g (j : ℕ) (z : Ω) := f z (d.target z) (d.fieldValue j z)
  have hl (j : ℕ) : ∀ᵐ z ∂μ,
      Tendsto (fun k => f z (d.low k z d.x) (d.atLevel j k z)) atTop (𝓝 (g j z)) := by
    filter_upwards [d.point,d.atLevel_limit j] with z hz h'
    exact (hf z).continuousAt.tendsto.comp ((hz.1 d.x).prodMk_nhds h')
  have ha (j : ℕ) := zero_limit hc (hm j) (hb j) (hl j) (he j)
  have hg : ∀ᵐ z ∂μ,
      Tendsto (fun j => g j z) atTop (𝓝 (f z (d.target z) (clip (d.target z)))) := by
    filter_upwards [d.fieldValue_limit] with z hz
    exact (hf z).continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=d.target z)).prodMk_nhds hz)
  obtain ⟨h,h₁,h₂⟩ := zero_limit hc (fun j => (ha j).2.1) (fun j => (ha j).2.2) hg
    (fun j => (ha j).1)
  exact ⟨h,hc.mono' h₁ h₂⟩

theorem no_cylinders {w p : Ω → ℝ} (hw : Integrable w μ) (hi : Integrable p μ)
    (hp : 0 ≤ᵐ[μ] p) (hn : ¬ p =ᵐ[μ] 0) :
    ¬ ∀ j k, (∫ z, (clip (d.low k z d.x) - d.atLevel j k z) * w z -
      gain (d.low k z d.x) * p z ∂μ) = 0 := by
  intro he
  let f (z : Ω) (a e : ℝ) := (clip a-e) * w z - gain a * p z
  have hf (z : Ω) : Continuous fun a : ℝ × ℝ => f z a.1 a.2 := by
    unfold f clip gain
    fun_prop (disch:=intro; positivity)
  have hm (j k : ℕ) :
      AEStronglyMeasurable (fun z => f z (d.low k z d.x) (d.atLevel j k z)) μ := by
    have hu := d.measU k d.x
    have hc : Measurable clip := by unfold clip; fun_prop
    have hg : Measurable gain := by unfold gain; fun_prop
    exact ((((hc.comp hu).sub (d.atLevel_measurable j k)).aestronglyMeasurable).mul
      hw.aestronglyMeasurable).sub
      ((hg.comp hu).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  have hb (j k : ℕ) : ∀ᵐ z ∂μ,
      ‖f z (d.low k z d.x) (d.atLevel j k z)‖ ≤ |w z| + |p z| := by
    exact Eventually.of_forall fun z => by
      unfold f
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (witness_bound _ _ _ _ _ _)
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (gain_abs _)
  obtain ⟨hh,hg⟩ := d.two_steps (hw.abs.add hi.abs) hf hm hb he
  apply detect (f:=fun z => -f z (d.target z) (clip (d.target z))) hn hg.neg _ (by rw [integral_neg,hh,neg_zero])
  filter_upwards [d.target_pos,hp] with z hz hp'
  simp only [f,sub_self,zero_mul,zero_sub,neg_neg]
  exact ⟨mul_nonneg (gain_bound hz).1.le hp',
    fun h => (mul_eq_zero.mp h).resolve_left (gain_bound hz).1.ne'⟩

end Observations
#print axioms Observations.two_steps
#print axioms Observations.no_cylinders
end Kinetic
end ADM.MovingGauge.Horizontal
