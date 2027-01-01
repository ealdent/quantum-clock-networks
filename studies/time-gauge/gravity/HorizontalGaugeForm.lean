import HorizontalGaugeCost

/-! # A first-variation criterion even without a domain for products -/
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
    {B : Ω → ℝ} {x y : Lp ℂ 2 μ} {h : d.Observed μ B}

private theorem norm_sq (x : Lp ℂ 2 μ) : ‖x‖^2 = ∫ z, ‖x z‖^2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) x x)]
  exact integral_congr_ae (Eventually.of_forall fun _ => inner_self_eq_norm_sq _)

/-- y = H x, Y j = H (op j x). Only a bound on the commutator
applied to x is needed. In a first order realization u and v are the
two scaled variations, and w is the gate derivative. The dominating
function can depend on x but must work for every block. -/
structure Motion (h : d.Observed μ B) (x y : Lp ℂ 2 μ) (Y : ℕ → Lp ℂ 2 μ) where
  u : ℕ → Ω → E
  v : ℕ → Ω → E
  w : Ω → ℝ
  small : ∀ᵐ z ∂μ, Tendsto (fun j => ‖u j z‖) atTop (𝓝 0) ∧
    Tendsto (fun j => ‖v j z‖) atTop (𝓝 0)
  rule : ∀ j, ∀ᵐ z ∂μ, ‖(Y j - h.op j y) z‖ ≤
    |d.variation j z (u j z) (v j z) (w z)| * ‖x z‖
  cost : ∃ C : Ω → ℝ, Integrable (fun z => (C z * ‖x z‖)^2) μ ∧
    ∀ j, ∀ᵐ z ∂μ, ‖u j z‖ + ‖v j z‖ + d.δ j * |w z| ≤ C z

variable {Y : ℕ → Lp ℂ 2 μ}

theorem Motion.vanish (m : Motion h x y Y) : Tendsto Y atTop (𝓝 0) := by
  let F (j : ℕ) := Y j - h.op j y
  obtain ⟨C,hi,hb⟩ := m.cost
  have hl : ∀ᵐ z ∂μ, Tendsto (fun j => ‖F j z‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [m.small,ae_all_iff.mpr m.rule] with z hz he
    have ht := d.variation_zero (z:=z) (u:=fun j => m.u j z) (v:=fun j => m.v j z)
      (m.w z) hz.1 hz.2
    have hf : Tendsto (fun j => ‖F j z‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) he (by simpa using ht.abs.mul_const ‖x z‖)
    simpa using hf.pow 2
  have ht : Tendsto (fun j => ∫ z, ‖F j z‖^2 ∂μ) atTop (𝓝 (∫ _z : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun j =>
      (mass_integrable (F j)).aestronglyMeasurable) hi (fun j => ?_) hl
    filter_upwards [hb j,m.rule j] with z hz he
    have hh := (d.variation_bound j z (m.u j z) (m.v j z) (m.w z)).trans hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖F j z‖)]
    exact pow_le_pow_left₀ (norm_nonneg _) (he.trans
      (mul_le_mul_of_nonneg_right hh (norm_nonneg _))) 2
  have hs : Tendsto F atTop (𝓝 0) := by
    simp_rw [← norm_sq,integral_zero] at ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Real.sqrt_sq (norm_nonneg _)] using ht.sqrt
  simpa [F] using hs.add (h.apply_zero y)

theorem Approx.no_horizontal {I : ℕ → Type} [∀ n, Fintype (I n)] (A : Approx h x I)
    (hx : x ≠ 0) {u v : Lp ℂ 2 μ} {U V : ℕ → Lp ℂ 2 μ}
    (hu : Motion h x u U) (hv : Motion h x v V) :
    ¬ A.Matches (fun j => ⟪U j,v⟫_ℂ - ⟪V j,u⟫_ℂ) :=
  A.no_form hx u v hu.vanish hv.vanish

end Blocks
#print axioms Blocks.Motion.vanish
#print axioms Blocks.Approx.no_horizontal
end ADM.MovingGauge.Horizontal
