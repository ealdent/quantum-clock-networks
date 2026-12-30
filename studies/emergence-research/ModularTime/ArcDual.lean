import ModularTime.ArcAverage

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

variable {W β s : ℝ} {x q : I → ℝ} {c d : I → ℂ}

/-- Spectral data for an orthogonal signal from a space containing a reading
and its derivative. The energies have been multiplied by the duration. -/
def feasible (W β s : ℝ) (x : I → ℝ) (c d : I → ℂ) :=
  0 < s ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ W) ∧
  (∑ i, population c i = 1) ∧ (∑ i, population d i = 1) ∧
  null x (population d) ∧ (∑ i, conj (d i)*c i = (√β:ℝ)) ∧
  (∑ i, conj (d i)*c i*(energy x s i:ℂ) = 0)

namespace Arc
variable (P : Arc)

omit [DecidableEq I] in
theorem necessary (m : W ≤ 2*P.T) (h : 0 < β) (f : feasible W β s x c d) :
    β < P.threshold := by
  obtain ⟨v,a,l,n,r,u,t,g⟩ := f
  have j : ∑ i, conj (d i)*c i*((P.T-x i:ℝ):ℂ) = ((√β*(P.T+s):ℝ):ℂ) := by
    calc
      _ = ∑ i, (conj (d i)*c i*((P.T+s:ℝ):ℂ) - conj (d i)*c i*(energy x s i:ℂ)) := by
        apply sum_congr rfl
        intro i _
        unfold energy
        push_cast
        ring
      _ = _ := by rw [sum_sub_distrib,← sum_mul,t,g];push_cast;ring
  rw [threshold,lt_div_iff₀ (sq_pos_of_pos P.Tpos),← P.balance r u]
  have o := test_weight _ n j
  rw [mul_pow,sq_sqrt h.le] at o
  refine lt_add_of_lt_of_nonneg (lt_of_lt_of_le ?_ o)
    (sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (P.nonnegative (a i) ((l i).trans m))))
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) P.Tpos.le (by norm_num)) h

omit [DecidableEq I] in
theorem realizes {α p : ℝ} (a : 0 < α) (b : 0 < p) (l : p < 1)
    (h : α/p < P.threshold) (g : ∀ i, 0 ≤ x i)
    (k : ∀ i, 0 < q i) (n : ∑ i, q i = 1) (u : null x q)
    (t : ∀ i, P.slack (x i) = 0) (r : ∑ i, q i*x i^2 = P.T*mean x q) :
    ∃ s, 0 < s ∧ Extra.setup (energy x s) q α p 2 := by
  apply synthesize a b l g k n
  have e : P.T*mean x q = P.A := by
    have j := P.cost n u
    simp only [t,mul_zero,sum_const_zero,r] at j
    linarith
  have m : 0 < mean x q := pos_of_mul_pos_right (e.symm ▸ P.Apos) P.Tpos.le
  rw [threshold,lt_div_iff₀ (sq_pos_of_pos P.Tpos),← e] at h
  rw [variance,r]
  apply lt_of_mul_lt_mul_left _ P.Tpos.le
  linarith [mul_lt_mul_of_pos_right h m]

end Arc

end Bandwidth

end ModularTime.Krylov
end
