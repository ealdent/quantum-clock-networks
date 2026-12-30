import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- No for the yes line through a unit vector. -/
def no (u x : H) := x - ⟪u,x⟫_ℂ • u

variable {u v : H}

theorem self (hu : ‖u‖ = 1) : ⟪u,u⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,hu]; simp

theorem zero (hu : ‖u‖ = 1) (x : H) : ⟪u,no u x⟫_ℂ = 0 := by
  rw [no,inner_sub_right,inner_smul_right,self hu,mul_one,sub_self]

theorem side (u v : H) : ‖⟪u,v⟫_ℂ‖ = ‖⟪v,u⟫_ℂ‖ := by
  rw [← inner_conj_symm]
  exact Complex.norm_conj _

theorem split (hu : ‖u‖ = 1) (x : H) :
    ‖⟪u,x⟫_ℂ‖^2 + ‖no u x‖^2 = ‖x‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (⟪u,x⟫_ℂ • u)
    (no u x) (𝕜 := ℂ) (by rw [inner_smul_left,zero hu,mul_zero])
  rw [norm_smul,hu,mul_one,show ⟪u,x⟫_ℂ • u + no u x = x by unfold no; abel] at h
  linarith

theorem drop (hu : ‖u‖ = 1) (x : H) : ‖no u x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith [split hu x,sq_nonneg ‖⟪u,x⟫_ℂ‖]

theorem size_step (hu : ‖u‖ = 1) (x : H) : ‖x - no u x‖ = ‖⟪u,x⟫_ℂ‖ := by
  rw [no,sub_sub_cancel,norm_smul,hu,mul_one]

theorem dual (u x y : H) : ⟪no u x,y⟫_ℂ = ⟪x,no u y⟫_ℂ := by
  rw [no,no,inner_sub_right,inner_sub_left,inner_smul_right,inner_smul_left,inner_conj_symm]
  ring

/-- If a no follows a no, the square survival factor is bounded below
    by the squared overlap of the two yes vectors. -/
theorem ratio (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {x : H} (p : ⟪u,x⟫_ℂ = 0) :
    ‖⟪u,v⟫_ℂ‖ * ‖x‖ ≤ ‖no v x‖ := by
  have a := norm_inner_le_norm (𝕜 := ℂ) (no u v) x
  rw [dual,show no u x = x by simp [no,p]] at a
  have b := split hu v
  rw [hv] at b
  have m := pow_le_pow_left₀ (norm_nonneg _) a 2
  rw [mul_pow] at m
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  nlinarith only [split hv x,m,congrArg (fun z => z*‖x‖^2) b]

end ModularTime.Depth

