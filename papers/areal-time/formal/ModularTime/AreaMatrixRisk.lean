import ModularTime.AreaMatrixRoot

/-! A common slope criterion for calibrated phase-space readings.
This includes labels with different reference correlations. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Real Finset Cov
set_option maxHeartbeats 800000

abbrev Ground := {V : Cov // V.ground}
variable {I T : Type*} [Fintype I] {w : I → ℝ} {r b E : ℝ}

def matrixCost (w : I → ℝ) (A V : I → Ground) :=
  ∑ i, w i * (A i).val.loss (V i).val

def matrixPrice (w : I → ℝ) (A B : I → Ground) :=
  ∑ i, w i * (A i).val.price (B i).val

theorem matrix_support (hw : ∀ i, 0 ≤ w i) (v : T → ℝ) (u : T → I → Ground)
    (hb : 0 ≤ b) (hr : b*E ≤ r)
    (h : ∀ s t, ((v s-v t)/2)^2 ≤ r+b*(matrixPrice w (u s) (u t)-E)) :
    widthTest v (fun t => matrixCost w (u t)) E r (fun _ => b) := by
  refine ⟨fun _ => ⟨hb,hr⟩,fun s t x => ?_⟩
  have hh : |v s - v t|/2 ≤ √(r+b*(matrixPrice w (u s) (u t)-E)) :=
    Real.le_sqrt_of_sq_le (by rw [div_pow,sq_abs,← div_pow]; exact h s t)
  have he (p : ℝ) : r + b*(p-E) = r - b*E + b*p := by ring
  rw [he] at hh
  unfold radius
  rw [he,he]
  refine le_trans (show |v s-v t| ≤ 2*√(r-b*E+b*matrixPrice w (u s) (u t))
    by linarith only [hh]) ?_
  exact weighted_roots hw hb (sub_nonneg.mpr hr)
    (fun i => (u s i).val.loss (x i).val) (fun i => (u t i).val.loss (x i).val)
    (fun i => (u s i).val.price (u t i).val)
    (fun i => Cov.nonneg (u s i).property (x i).property.phys)
    (fun i => Cov.nonneg (u t i).property (x i).property.phys)
    (fun i => price_nonneg (u s i).property (u t i).property)
    (fun i => root_price (u s i).property (u t i).property (x i).property)

end ModularTime.Gowdy.Shared
