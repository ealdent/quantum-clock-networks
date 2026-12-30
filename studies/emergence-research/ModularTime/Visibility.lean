import ModularTime.AllowedOrbit

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]

def amplitude (q : I → ℝ) (z : I → ℂ) := ∑ i, q i * z i
def visible (q : I → ℝ) (z : I → ℂ) := 1 - ‖amplitude q z‖^2
def dephase (y : I → ℝ) (t : ℝ) (i : I) := Complex.exp (-Complex.I*(y i)*t)

variable {q x : I → ℝ} {z : I → ℂ}

omit [Fintype I] [DecidableEq I] in
theorem phases (y : I → ℝ) (t : ℝ) (i : I) : ‖dephase y t i‖ = 1 := by
  simp [dephase,Complex.norm_exp]

omit [DecidableEq I] in
theorem origin_shift (y q : I → ℝ) (s t : ℝ) :
    visible q (dephase (energy y s) t) = visible q (dephase y t) := by
  have k : amplitude q (dephase (energy y s) t) =
      Complex.exp (-Complex.I*s*t) * amplitude q (dephase y t) := by
    rw [amplitude,amplitude,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [dephase,dephase,energy,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
    ring
  rw [visible,k,norm_mul,Complex.norm_exp]
  simp [visible]

theorem survival (o : I) (g : ∀ i, 0 < q i) (n : ∑ i, q i = 1) (u : ∀ i, ‖z i‖ = 1) :
    2*q o-1 ≤ ‖amplitude q z‖ := by
  have k (i : I) : ‖q i * z i‖ = q i := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (g _),u,mul_one]
  have a := norm_sum_le (univ.erase o) (fun i => q i * z i)
  simp only [k] at a
  rw [← add_sum_erase _ _ (mem_univ o)] at n
  rw [amplitude,← add_sum_erase _ _ (mem_univ o)]
  have h := norm_sub_norm_le (q o*z o) (-∑ i ∈ univ.erase o, q i * z i)
  rw [sub_neg_eq_add,norm_neg,k] at h
  linarith

theorem bound [Nontrivial I] {o : I} {b : ℝ} (v : 0 < x o)
    (u : ∀ j, j ≠ o → x o < x j) (l : ∀ i, 0 < q i)
    (n : ∑ i, q i = 1) (k : b^2 * cost x q = 1)
    (m : 1/2 ≤ b^2) (t : ℝ) :
    visible q (dephase x t) < 1 - (2*b^2-1)^2 := by
  have r := necessity v u l k
  have p := survival o l n (phases x t)
  exact sub_lt_sub_left (pow_lt_pow_left₀ (by linarith : 2*b^2-1 < ‖amplitude q (dephase x t)‖)
    (by linarith) (by decide : (2:ℕ) ≠ 0)) _

end ModularTime.Krylov
end
