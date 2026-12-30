import ModularTime.NeedFour

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

variable {q x : I → ℝ} {β s W : ℝ} {c d : I → ℂ}

def second (x q : I → ℝ) := ∑ i, q i * x i ^ 2
def score (x q : I → ℝ) := variance x q / second x q

omit [DecidableEq I] in
theorem mean_ge (a : ∀ i, 0 ≤ x i) (l : ∀ i, 0 ≤ q i)
    (n : ∑ i, q i = 1) (g : null x q) : π/2 ≤ mean x q := by
  obtain ⟨r,t⟩ := null_phase g
  have z := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (margolus (a i)) (l i))
  have w (i) : q i * (π/2*(1-cos (x i))-sin (x i)) =
      π/2*q i-π/2*(q i*cos (x i))-q i*sin (x i) := by ring
  simp only [w,sum_sub_distrib,← mul_sum,n,r,t,mul_one,mul_zero,sub_zero] at z
  exact z

omit [DecidableEq I] in
theorem second_pos (a : ∀ i, 0 ≤ x i) (l : ∀ i, 0 ≤ q i)
    (n : ∑ i, q i = 1) (g : null x q) : 0 < second x q := by
  have b := pi_div_two_pos.trans_le (mean_ge a l n g)
  have w (i) : q i * (x i-mean x q)^2 =
      q i*x i^2 - 2*mean x q*(q i*x i) + (mean x q)^2*q i := by ring
  have y := sum_nonneg (s := univ) (fun i _ => mul_nonneg (l i) (sq_nonneg (x i-mean x q)))
  simp only [w,sum_add_distrib,sum_sub_distrib,← mul_sum,n] at y
  rw [show ∑ i, q i*x i = mean x q from rfl] at y
  unfold second
  linarith [sq_pos_of_pos b]

omit [DecidableEq I] in
theorem score_bound (h : 0 < β) (f : feasible W β s x c d) :
    β < score x (population d) := by
  obtain ⟨v,a,l,n,r,u,t,g⟩ := f
  let q := population d
  let M := mean x q
  let S := second x q
  have k : 0 < M := pi_div_two_pos.trans_le (mean_ge a (fun i => sq_nonneg _) r u)
  have y : 0 < S := second_pos a (fun i => sq_nonneg _) r u
  have j : ∑ i, conj (d i)*c i*((S-M*x i:ℝ):ℂ) = ((√β*(S+M*s):ℝ):ℂ) := by
    calc
      _ = ∑ i, (conj (d i)*c i*((S+M*s:ℝ):ℂ) - M*(conj (d i)*c i*(energy x s i:ℂ))) := by
        apply sum_congr rfl
        intro i _
        unfold energy
        push_cast
        ring
      _ = _ := by rw [sum_sub_distrib,← sum_mul,← mul_sum,t,g];push_cast;ring
  have e : ∑ i, q i*(S-M*x i)^2 = S*(S-M^2) := by
    have b (i) : q i*(S-M*x i)^2 = S^2*q i-2*S*M*(q i*x i)+M^2*(q i*x i^2) :=
      by ring
    simp only [b,sum_add_distrib,sum_sub_distrib,← mul_sum]
    rw [show ∑ i, q i = 1 from r,show ∑ i, q i*x i = M from rfl,
       show ∑ i, q i*x i^2 = S from rfl]
    ring
  have z := (test_weight _ n j).trans_eq e
  rw [mul_pow,sq_sqrt h.le] at z
  change β < (S-M^2)/S
  rw [lt_div_iff₀ y]
  apply lt_of_mul_lt_mul_left _ y.le
  have b := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (show S < S+M*s by linarith [mul_pos k v]) y.le (by decide : (2:ℕ) ≠ 0)) h
  linarith

end Bandwidth

end ModularTime.Krylov
end
