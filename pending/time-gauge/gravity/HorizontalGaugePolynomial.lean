import HorizontalGaugeShortcut

/-! # No weak DeWitt double commutator on a bounded chart state

The tests used are exactly (1 + U²) P − 1 with P a polynomial in
the invariant variables. The degree is finite at every test. There
is no assumption about closure of an infinite family of products. -/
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
    {w p : Ω → ℝ} {K : ℝ}

def Bounded (K : ℝ) (w p : Ω → ℝ) : Prop :=
  ∀ k, ∀ᵐ z ∂μ, (w z = 0 ∧ p z = 0) ∨ (∀ y, |d.low k z y| ≤ K) ∧ (∀ y, |d.high k z y| ≤ K)

def residual (w p : Ω → ℝ) (z : Ω) (a e : ℝ) :=
  ((1+a^2) * e - 1) * w z - 3 * a * e * p z

private def cap (w p : Ω → ℝ) (K : ℝ) (z : Ω) :=
  ((1+K^2)+1) * |w z| + 3*K * |p z|

private theorem cap_integrable (hw : Integrable w μ) (hi : Integrable p μ) (K : ℝ) :
    Integrable (cap w p K) μ :=
  (hw.abs.const_mul _).add (hi.abs.const_mul _)

omit [MeasurableSpace Ω] in
private theorem estimate (z : Ω) {a e : ℝ} (ha : |a| ≤ K) (he : 0 ≤ e ∧ e ≤ 1) :
    ‖residual w p z a e‖ ≤ cap w p K z := by
  have hk := (abs_nonneg _).trans ha
  have hs : a^2 ≤ K^2 := sq_le_sq' ((abs_le.mp ha).1) (abs_le.mp ha).2
  unfold residual cap
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (by positivity) he.1),abs_one]
    exact add_le_add_right ((mul_le_of_le_one_right (by positivity : 0 ≤ 1+a^2) he.2).trans
      (add_le_add_left hs 1)) 1
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_mul,abs_mul,abs_of_nonneg he.1,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  exact (mul_le_of_le_one_right (by positivity) he.2).trans
    (mul_le_mul_of_nonneg_left ha (by norm_num))

private theorem measurable_residual (hw : Integrable w μ) (hi : Integrable p μ)
    {a e : Ω → ℝ} (ha : Measurable a) (he : Measurable e) :
    AEStronglyMeasurable (fun z => residual w p z (a z) (e z)) μ :=
  (((((measurable_const.add (ha.pow_const 2)).mul he).sub measurable_const).aestronglyMeasurable).mul
    hw.aestronglyMeasurable).sub
    ((((measurable_const.mul ha).mul he).aestronglyMeasurable).mul hi.aestronglyMeasurable)

def Agrees (w p : Ω → ℝ) : Prop :=
  ∀ k (P : Formula), ∫ z, residual w p z (d.low k z d.x)
    (P.eval d.x (d.low k z) (d.high k z)) ∂μ = 0

theorem Agrees.at_output (hw : Integrable w μ) (hi : Integrable p μ)
    (hK : d.Bounded K w p) (he : d.Agrees w p) (j k : ℕ) :
    (∫ z, residual w p z (d.low k z d.x) (d.atLevel j k z) ∂μ) = 0 := by
  obtain ⟨P,hP⟩ := recovery_polynomials K d.r d.x d.v j
  let e := fun n z => (P n).eval d.x (d.low k z) (d.high k z)
  let f := fun n z => residual w p z (d.low k z d.x) (e n z)
  have hm : ∀ n, AEStronglyMeasurable (f n) μ := fun n =>
    measurable_residual hw hi (d.measU k d.x)
      ((P n).measurable d.x (d.measU k) (d.measB k))
  have hb (n : ℕ) : ∀ᵐ z ∂μ, ‖f n z‖ ≤ cap w p K z := by
    filter_upwards [hK k] with z hz
    rcases hz with hz|hz
    · simp [f,residual,cap,hz]
    exact estimate _ (hz.1 _) ((hP _ _ hz.1 hz.2).1 n)
  have hl : ∀ᵐ z ∂μ, Tendsto (fun n => f n z) atTop
      (𝓝 (residual w p z (d.low k z d.x) (d.atLevel j k z))) := by
    filter_upwards [hK k] with z hz
    rcases hz with hz|hz
    · simp [f,residual,hz]
    have hc : Continuous fun t => residual w p z (d.low k z d.x) t := by
      unfold residual
      fun_prop
    exact hc.continuousAt.tendsto.comp (hP _ _ hz.1 hz.2).2
  exact (zero_limit (cap_integrable hw hi K) hm hb hl (fun n => he k (P n))).1

theorem no_polynomials (hw : Integrable w μ) (hi : Integrable p μ)
    (hp : 0 ≤ᵐ[μ] p) (hn : ¬ p =ᵐ[μ] 0) (hK : d.Bounded K w p) :
    ¬ d.Agrees w p := by
  intro he
  have hm (j k : ℕ) := measurable_residual hw hi (d.measU k d.x) (d.atLevel_measurable j k)
  have hb (j k : ℕ) : ∀ᵐ z ∂μ,
      ‖residual w p z (d.low k z d.x) (d.atLevel j k z)‖ ≤ cap w p K z := by
    filter_upwards [hK k] with z hz
    rcases hz with hz|hz
    · simp [residual,cap,hz]
    exact estimate _ (hz.1 _) (d.atLevel_le _ _ _)
  obtain ⟨hh,hg⟩ := d.two_steps (f:=residual w p) (cap_integrable hw hi K)
    (by intro z; unfold residual; fun_prop) hm hb (Agrees.at_output d hw hi hK he)
  apply detect (f:=fun z => -residual w p z (d.target z) (clip (d.target z)))
    hn hg.neg _ (by rw [integral_neg,hh,neg_zero])
  filter_upwards [d.target_pos,hp] with z hz hp'
  have h1 : (1+d.target z^2) * clip (d.target z) = 1 := by
    unfold clip
    field_simp
  simp only [residual,h1,sub_self,zero_mul,zero_sub,neg_neg]
  have h2 := (clip_bound (d.target z)).1
  have h3 : 0 < 3 * d.target z * clip (d.target z) := by positivity
  exact ⟨mul_nonneg h3.le hp',fun h => (mul_eq_zero.mp h).resolve_left h3.ne'⟩

end Observations
#print axioms Observations.Agrees.at_output
#print axioms Observations.no_polynomials
end Kinetic
end ADM.MovingGauge.Horizontal
