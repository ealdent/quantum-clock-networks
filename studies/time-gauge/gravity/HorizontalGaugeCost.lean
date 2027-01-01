import HorizontalGaugeShift

/-! # Consequences for products, regulator vectors and graph norms -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory
namespace Blocks
variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} {d : Blocks Ω E}
    {B : Ω → ℝ} {x : Lp ℂ 2 μ} {h : d.Observed μ B}
    {I : ℕ → Type} [∀ n, Fintype (I n)]

theorem Observed.apply_zero (h : d.Observed μ B) (y : Lp ℂ 2 μ) :
    Tendsto (fun j => h.op j y) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j => (h.op j).le_opNorm y)
    (by simpa using h.small.norm.mul_const ‖y‖)

namespace Approx
variable (A : Approx h x I)

/-- A uniformly positive lower bound in the order of limits forced
by a regulator. The starting regulator may depend on the test. -/
theorem drift (hx : x ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ᶠ n in atTop, C ≤ ‖A.spatial j n‖ := by
  obtain ⟨hl,hp⟩ := h.paid x
  have hp' := hp hx
  refine ⟨d.payment B x / 8,by positivity,?_⟩
  filter_upwards [hl.eventually (lt_mem_nhds (half_lt_self hp'))] with j hj
  have hpos : 0 < d.current j x := (half_pos hp').trans hj
  filter_upwards [(A.transfer j).eventually (lt_mem_nhds (half_lt_self hpos))] with n hn
  linarith only [hj,hn,neg_le_abs (A.spatial j n).re,Complex.abs_re_le_norm (A.spatial j n)]

theorem divergence (hx : x ≠ 0) (Y : ℕ → Lp ℂ 2 μ)
    (hy : ∀ j n, ⟪h.op j x,Y n⟫_ℂ = A.spatial j n) :
    Tendsto (fun n => ‖Y n‖) atTop atTop := by
  obtain ⟨C,hC,hb⟩ := A.drift hx
  apply tendsto_atTop.mpr
  intro M
  have ht : Tendsto (fun j => ‖h.op j x‖ * M) atTop (𝓝 0) := by
    simpa using (h.apply_zero x).norm.mul_const M
  obtain ⟨j,hj,hl⟩ := (hb.and (ht.eventually (gt_mem_nhds hC))).exists
  filter_upwards [hj] with n hn
  by_contra! hlt
  rw [← hy] at hn
  exact hl.not_ge ((hn.trans (norm_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)))

/-- If a commutator identity holds only as a form, some unscaled
tested output must cost at least a constant times the inverse scale.
u and v are the two normal outputs on x.  U and V are the outputs
on (op j / δ j) x. -/
theorem graph_cost (hx : x ≠ 0) (u v : Lp ℂ 2 μ) (U V : ℕ → Lp ℂ 2 μ)
    (hw : A.Matches fun j => (d.δ j:ℂ) * (⟪U j,v⟫_ℂ - ⟪V j,u⟫_ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, C / d.δ j ≤ ‖U j‖ * ‖v‖ + ‖V j‖ * ‖u‖ := by
  obtain ⟨C,hC,hb⟩ := A.charge hx hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with j hj
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (d.scale j).1] at hj
  apply (div_le_iff₀' (d.scale j).1).mpr
  exact hj.trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))
    (d.scale j).1.le)

/-- No need for either product of normal operators to exist. -/
theorem no_form (hx : x ≠ 0) (u v : Lp ℂ 2 μ) {U V : ℕ → Lp ℂ 2 μ}
    (hu : Tendsto U atTop (𝓝 0)) (hv : Tendsto V atTop (𝓝 0)) :
    ¬ A.Matches (fun j => ⟪U j,v⟫_ℂ - ⟪V j,u⟫_ℂ) := by
  refine A.no_small hx ?_
  simpa using (hu.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=v))).sub
    (hv.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=u)))

end Approx
end Blocks
#print axioms Blocks.Approx.drift
#print axioms Blocks.Approx.divergence
#print axioms Blocks.Approx.graph_cost
#print axioms Blocks.Approx.no_form
end ADM.MovingGauge.Horizontal
