import ModularTime.NoStep

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Probability of no at u, then v, then u again, and so on.
    The integer argument counts the switches *after* the first no. -/
def alternate (u v x : H) : ℕ → ℝ
  | 0 => ‖no u x‖^2
  | n+1 => alternate v u (no u x) n

variable {u v x z : H}

private lemma component (hu : ‖u‖ = 1) (a b : ℂ) (h : ⟪u,z⟫_ℂ = 0) :
    no u (z + a • u + b • v) = z + b • no u v := by
  simp only [no,inner_add_right,inner_smul_right,h,self hu]
  module

private lemma value (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (p : ⟪u,z⟫_ℂ = 0) (q : ⟪v,z⟫_ℂ = 0) (b : ℂ) :
    ‖z + b • no u v‖^2 = ‖z‖^2 + ‖b‖^2*(1-‖⟪u,v⟫_ℂ‖^2) := by
  have hz : ⟪z,no u v⟫_ℂ = 0 := by
    rw [← inner_conj_symm,dual,show no u z = z by simp [no,p],q,map_zero]
  have t := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) z (b • no u v)
    (by rw [inner_smul_right,hz,mul_zero])
  rw [norm_smul] at t
  have a := split hu v
  rw [hv] at a
  linear_combination t + ‖b‖^2*a

private lemma next (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (p : ⟪u,z⟫_ℂ = 0) (q : ⟪v,z⟫_ℂ = 0) (b : ℂ) :
    ‖no v (z + b • no u v)‖^2 =
       ‖z‖^2 + (‖z + b • no u v‖^2 - ‖z‖^2)*‖⟪u,v⟫_ℂ‖^2 := by
  rw [value hu hv p q,show z + b • no u v = z + b • v + (-(b*⟪u,v⟫_ℂ)) • u by
    unfold no;module, component hv _ _ q, value hv hu q p,side v u,norm_neg,norm_mul]
  ring

theorem alternating (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (p : ⟪u,z⟫_ℂ = 0)
    (q : ⟪v,z⟫_ℂ = 0) (a b : ℂ) (h : x = z + a • u + b • v) (n : ℕ) :
    alternate u v x n =
      ‖z‖^2 + (‖no u x‖^2 - ‖z‖^2)*(‖⟪u,v⟫_ℂ‖^2)^n := by
  induction n generalizing u v x a b with
  | zero => rw [alternate,pow_zero];ring
  | succ n ih =>
    have y : no u x = z + b • no u v := by rw [h,component hu _ _ p]
    have m : no u x = z + b • v + (-(b*⟪u,v⟫_ℂ)) • u := by rw [y];unfold no;module
    rw [alternate, ih hv hu q p b (-(b*⟪u,v⟫_ℂ)) m, y, next hu hv p q, side v u,pow_succ]
    ring

end ModularTime.Depth

