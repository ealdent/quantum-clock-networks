import ClockFlow.LatchPump

/-! Upper bound for any common unread state that can deliver
every target with probability q. The matrix inputs are the
square-root measurement and the eigenvalues of the uniform mixture. -/
noncomputable section
namespace ClockFlow.Latch
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]
variable {q ε : ℝ}

theorem unread (q : ℝ) (s r : I → ℝ) (h : ∀ i, q*s i ≤ r i)
    (norm : ∑ i, r i ≤ 1) : q * ∑ i, s i ≤ 1 := by
  rw [mul_sum]
  exact (sum_le_sum (fun i _ => h i)).trans norm

theorem read (t : J → ℝ) (d : I → ℝ) (h : 0 ≤ q) (n : (0:ℝ) < Fintype.card I)
    (root : (∑ i, d i)^2 = Fintype.card I * (∑ j, t j)^2)
    (test : q * ∑ i, (d i)^2 ≤ 1) :
    q*(∑ j, t j)^2 ≤ 1 := by
  have c := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) d
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,root] at c
  have k := le_of_mul_le_mul_left c n
  exact (mul_le_mul_of_nonneg_left k h).trans test

theorem gap (t : J → ℝ) {r : ℝ}
    (norm : ∑ j, (t j)^2 = 1) (inv : r * ∑ j, t j = 1) :
    ∑ j, ((t j-r)^2 * t j * (t j+2*r)) = (∑ j, (t j)^4)-r^2 := by
  calc
    _ = ∑ j, ((t j)^4-3*r^2*(t j)^2+2*r^3*t j) := by
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,norm]
      linarith only [congrArg (fun x => 2*r^2*x) inv]

theorem purity (t : J → ℝ) (pos : ∀ j, 0 < t j)
    (norm : ∑ j, (t j)^2 = 1) (test : q*(∑ j, t j)^2 ≤ 1) :
    q ≤ ∑ j, (t j)^4 ∧
      (q = ∑ j, (t j)^4 → ∀ j, t j = (∑ k, t k)⁻¹) := by
  have ne : (univ : Finset J).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at norm
    norm_num at norm
  have p := sum_pos (s := univ) (fun i _ => pos i) ne
  let r := (∑ j, t j)⁻¹
  have y : 0 < r := inv_pos.mpr p
  have k : q ≤ r^2 := by
    rw [show r^2=1/(∑ j, t j)^2 by unfold r; rw [inv_pow,one_div]]
    exact (le_div_iff₀ (by positivity)).mpr test
  have g := gap t norm (inv_mul_cancel₀ p.ne')
  have l (j) (_ : j ∈ (univ : Finset J)) :
      0 ≤ (t j-r)^2 * t j * (t j+2*r) := by have := pos j; positivity
  have w := sum_nonneg l
  unfold r at k l w
  refine ⟨by linarith,fun h j => ?_⟩
  have z := (sum_eq_zero_iff_of_nonneg l).mp (by linarith) j (mem_univ _)
  have m : t j+2*r ≠ 0 := by linarith [pos j]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right m)).resolve_right (pos j).ne'))

theorem overlaps [DecidableEq I] (g : I → I → ℝ)
    (same : ∀ i, g i i = 1) (other : ∀ i j, i ≠ j → g i j ≤ ε) :
    ∑ i, ∑ j, g i j ≤ Fintype.card I * (1+((Fintype.card I:ℝ)-1)*ε) := by
  have h (i : I) : ∑ j, g i j ≤ 1+((Fintype.card I:ℝ)-1)*ε := by
    trans ∑ j, ((if j=i then 1-ε else 0)+ε)
    · refine sum_le_sum fun j _ => ?_
      by_cases e : j=i
      · simp [e,same]
      simpa [e] using other i j (Ne.symm e)
    simp [sum_add_distrib]
    exact le_of_eq (by ring)
  simpa only [sum_const,nsmul_eq_mul,card_univ] using
    sum_le_sum (s := univ) (fun i _ => h i)

end ClockFlow.Latch
