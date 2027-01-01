import GowdyOrbitReadRayTest
import GowdyOrbitCross

/-! # A coincidence at one nonzero scale would force a coincidence at all scales -/
noncomputable section
namespace ADM.Gowdy.OrbitRead
open Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Physical OrbitLimit
open scoped InnerProductSpace ComplexConjugate
variable {X Y X' Y' : ℕ → ℝ} {r t : ℝ}

theorem normalize_gram (hs : Summable (fun i => X i ^ 2 + Y i ^ 2))
    (ht : Summable (fun i => X' i ^ 2 + Y' i ^ 2)) (r R : ℝ) :
    Degenerate (prepared X Y r) (prepared X' Y' r) (prepared X Y R) (prepared X' Y' R) ↔
      Degenerate (projection X Y r) (projection X' Y' r)
        (projection X Y R) (projection X' Y' R) := by
  have h₁ (z : ℝ) : (weight X Y z : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (weight_pos hs z).ne')
  have h₂ (z : ℝ) : (weight X' Y' z : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (weight_pos ht z).ne')
  simp only [prepared,if_neg (weight_pos hs _).ne',if_neg (weight_pos ht _).ne']
  rw [scale_degenerate _ _ (h₁ r) (h₂ r)]
  unfold Degenerate
  simp only [inner_smul_right]
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ ⟪projection X Y r,projection X' Y' R⟫_ℂ,
    mul_comm ((weight X' Y' R : ℂ)⁻¹)]
  exact mul_right_inj' (mul_ne_zero (h₁ R) (h₂ R))

theorem propagate (hs : Summable (fun i => X i ^ 2 + Y i ^ 2))
    (ht : Summable (fun i => X' i ^ 2 + Y' i ^ 2)) (hr : r ≠ 0)
    (he : ‖⟪prepared X Y r,prepared X' Y' r⟫_ℂ‖^2 = 1) (t : ℝ) :
    ‖⟪prepared X Y t,prepared X' Y' t⟫_ℂ‖^2 = 1 := by
  let R := t^2/r
  have hh : r * R = t^2 := mul_div_cancel₀ _ hr
  have h := (normalize_gram hs ht r R).mp
    (singular (prepared_unit _ _ _) (prepared_unit _ _ _) he _ _)
  refine perfect (prepared_unit _ _ _) (prepared_unit _ _ _) ((normalize_gram hs ht t t).mpr ?_)
  rw [Degenerate,OrbitCross.mixed hs hs hh,OrbitCross.mixed ht ht hh,
    OrbitCross.mixed hs ht hh,OrbitCross.mixed ht hs hh] at h
  have hne (z : ℝ) := Complex.ofReal_ne_zero.mpr (Real.exp_pos z).ne'
  exact (degenerate_iff (hne _) (hne _) (hne _) (hne _)).mp h

#print axioms normalize_gram
#print axioms propagate

end ADM.Gowdy.OrbitRead
