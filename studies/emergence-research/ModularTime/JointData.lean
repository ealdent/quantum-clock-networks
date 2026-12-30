import ModularTime.PolynomialTrial

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

variable {xq q : I → ℝ} {b p : ℝ} {c d : I → ℂ}

def prefixLaw (k : ℕ) (xq : I → ℝ) (c d : I → ℂ) (b : ℝ) :=
  ∀ n : ℕ, n ≤ k → ∑ i, conj (d i) * c i * (xq i:ℂ)^n = b*(0:ℂ)^n

def admissible (k : ℕ) (xq q : I → ℝ) (β : ℝ) :=
  ∀ F : ℝ[X], F.natDegree ≤ k → β*(F.eval 0)^2 ≤ ∑ i, q i*(F.eval (xq i))^2

omit [DecidableEq I] in
theorem polynomial_law (h : prefixLaw k xq c d b) (F : ℝ[X]) (g : F.natDegree ≤ k) :
    ∑ i, conj (d i)*c i*((F.eval (xq i):ℝ):ℂ) = ((b * F.eval 0:ℝ):ℂ) := by
  have m : F.natDegree < k+1 := Nat.lt_succ_of_le g
  simp only [eval_eq_sum_range' m,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_zero,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n t
  rw [mul_left_comm,← h n (Nat.le_of_lt_succ (mem_range.mp t)),mul_sum]
  apply sum_congr rfl
  intro i _
  ring

omit [DecidableEq I] in
theorem permits (h : prefixLaw k xq c d b) (n : ∑ i, population c i = 1) :
    admissible k xq (population d) (b^2) := by
  intro F t
  rw [← mul_pow]
  exact test_weight _ n (polynomial_law h F t)

omit [DecidableEq I] in
theorem average_H (n : ∑ i, q i = 1) (g : null xq q) : ∑ i, q i * H (xq i) = π/2 := by
  obtain ⟨r,t⟩ := null_phase g
  have w (i) : q i * H (xq i) = π/2*q i-π/2*(q i*cos (xq i))-q i*sin (xq i) :=
    by unfold H;ring
  simp only [w,sum_sub_distrib,← mul_sum,n,r,t,mul_one,mul_zero,sub_zero]

omit [DecidableEq I] in
theorem credit (a : ∀ i, xq i < B) (n : ∑ i, q i = 1) (v : 0 < p)
    (u : p*B*Ambient.capital xq q B ≤ 1) :
    ∑ i, q i*(xq i/(B-xq i)) ≤ (1-p)/p := by
  have w (i) : q i*(xq i/(B-xq i)) = B*(q i/(B-xq i))-q i := by
    have e := sub_pos.mpr (a i)
    field_simp
    ring
  simp only [w,sum_sub_distrib,← mul_sum,n,le_div_iff₀ v]
  unfold Ambient.capital at u
  linarith

end Joint

end Bandwidth

end ModularTime.Krylov
end
