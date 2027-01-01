import ClockFlow.Chebyshev

/-! Separation of the two readings supplies all low mixed moments.
Test them with the interval polynomial and with Lagrange factors. -/
noncomputable section
namespace ClockFlow.Distance
open Finset
variable {P : Type*} [Fintype P] {x w : P → ℝ} {t a : ℝ} {m : ℕ}

def Mixed (x w : P → ℝ) (t a : ℝ) (m : ℕ) :=
  ∀ k : ℕ, k ≤ m → ∑ j, (x j)^k * w j = -a*t^k

theorem Mixed.wave_test (h : Mixed x w t a m) (k l : ℕ) (e : k+l ≤ m) :
    ∑ j, x j^k * wave l (x j) * w j = -a*t^k * wave l t := by
  induction l using Nat.twoStepInduction generalizing k with
  | zero => simpa only [wave,mul_one] using h k e
  | one =>
    simpa only [wave,pow_succ,← mul_assoc,mul_assoc] using h (k+1) e
  | more l p q =>
    have c (r b : ℝ) : r^k * wave (l+2) r * b =
        2*(r^(k+1)*wave (l+1) r*b)-r^k*wave l r*b := by rw [wave,pow_succ]; ring
    simp only [c,sum_sub_distrib,← mul_sum]
    rw [q (k+1) (by omega),p k (by omega),show wave (l+2) t = 2*t*wave (l+1) t - wave l t by rw [wave],pow_succ]
    ring

theorem Mixed.filter (h : Mixed x w t a m) :
    ∑ j, wave m (x j) * w j = -a*wave m t := by
  simpa using h.wave_test 0 m (by simp)

theorem Mixed.products (h : Mixed x w t a m) (s : Finset ℝ) {k : ℕ} (e : k+s.card ≤ m) :
    ∑ j, (x j)^k * (∏ v ∈ s, (x j-v))*w j = -a*t^k*(∏ v ∈ s, (t-v)) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using h k (by simpa using e)
  | @insert v s ne ih =>
    rw [card_insert_of_notMem ne] at e
    have c (r b : ℝ) : r^k*(∏ y ∈ insert v s, (r-y))*b =
        r^(k+1)*(∏ y ∈ s, (r-y))*b - v*(r^k*(∏ y ∈ s, (r-y))*b) := by
      rw [prod_insert ne,pow_succ]; ring
    simp only [c,sum_sub_distrib,← mul_sum]
    rw [ih (k := k+1) (by omega),ih (k := k) (by omega),prod_insert ne,pow_succ]
    ring

def basis (m : ℕ) (v t : ℝ) := ∏ y ∈ (nodes m).erase v, (t-y)

theorem basis_nonzero {v t : ℝ} (h : 1 < t ∨ v = t) (m : ℕ) : basis m v t ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro y hy
  obtain ⟨e,k⟩ := mem_erase.mp hy
  rcases h with p|rfl
  · exact sub_ne_zero.mpr ((node_le k).trans_lt p).ne'
  exact sub_ne_zero.mpr (Ne.symm e)

theorem Mixed.atom (h : Mixed x w t a m)
    (support : ∀ j, w j ≠ 0 → x j ∈ nodes m) {v : ℝ} (hit : v ∈ nodes m) :
    (∑ j ∈ univ.filter (fun j => x j = v), w j) * basis m v v = -a*basis m v t := by
  have n := count m
  have p := h.products ((nodes m).erase v) (k := 0) (by rw [card_erase_of_mem hit]; omega)
  simp only [pow_zero,one_mul,mul_one] at p
  rw [sum_filter,sum_mul,basis,basis,← p]
  apply sum_congr rfl
  intro j _
  by_cases e : x j = v
  · rw [if_pos e,e,mul_comm]
  rw [if_neg e,zero_mul]
  by_cases b : w j = 0
  · simp [b]
  rw [prod_eq_zero (mem_erase.mpr ⟨e,support _ b⟩) (sub_self _),zero_mul]

end ClockFlow.Distance
