import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum

/- **There really are that many moments.** The page before gives a largest number of moments. This page shows that a movement does pass through many of them. The state is again a sum of parts with different energies `E e` and weights `P e`. If one waits long enough, one finds times at which the states have very little in common. With `K` times, any two of the states have at most about `(K - 1) * ∑ P²` in common, as a probability. So if the sum of the squares is small, that is, if the entropy is large, there is a long row of moments that can be told apart in pairs. -/
namespace Manytimes
open scoped ComplexConjugate

variable {κ : Type*} [Fintype κ]

/-- What the state has in common with itself after the time `t`. -/
noncomputable def common (P E : κ → ℝ) (t : ℝ) : ℂ := ∑ e, (P e : ℂ) * Complex.exp ((E e * t : ℝ) * Complex.I)

theorem even (P E : κ → ℝ) (t : ℝ) : ‖common P E (-t)‖ = ‖common P E t‖ := by
  have h : common P E (-t) = conj (common P E t) := by
    rw [common, common, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast
    ring
  rw [h, Complex.norm_conj]

theorem square (P E : κ → ℝ) (t : ℝ) : ((‖common P E t‖ ^ 2 : ℝ) : ℂ) = ∑ e, ∑ f, ((P e * P f : ℝ) : ℂ) * Complex.exp (((E e - E f) * t : ℝ) * Complex.I) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, common, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  calc _ = (P e : ℂ) * P f * (Complex.exp ((E e * t : ℝ) * Complex.I) * Complex.exp ((E f * t : ℝ) * -Complex.I)) := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      push_cast
      congr 2
      ring

/-- A step in time so short that no two different energies look the same. -/
theorem step {E : κ → ℝ} (inj : Function.Injective E) : ∃ τ : ℝ, ∀ e f, e ≠ f → Complex.exp (((E e - E f) * τ : ℝ) * Complex.I) ≠ 1 := by
  set S : ℝ := 1 + 2 * ∑ e, |E e| with hS
  have S1 : 0 < S := by have := Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) => abs_nonneg (E e); linarith
  refine ⟨S⁻¹, fun e f ne h => ?_⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have r : (E e - E f) * S⁻¹ = n * (2 * Real.pi) := by
    have : (((E e - E f) * S⁻¹ : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]
      push_cast
      ring
    exact Complex.ofReal_inj.mp this
  have small : |(E e - E f) * S⁻¹| < 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr S1), ← div_eq_mul_inv, div_lt_one S1]
    have a := Finset.single_le_sum (fun e _ => abs_nonneg (E e)) (Finset.mem_univ e)
    have b := Finset.single_le_sum (fun e _ => abs_nonneg (E e)) (Finset.mem_univ f)
    have c := abs_sub (E e) (E f)
    linarith
  have n0 : n = 0 := by
    by_contra h0
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [r, abs_mul, abs_of_pos Real.two_pi_pos] at small
    have := Real.two_le_pi
    nlinarith
  rw [n0, Int.cast_zero, zero_mul] at r
  rcases mul_eq_zero.mp r with h | h
  · exact ne (inj (sub_eq_zero.mp h))
  · exact (inv_pos.mpr S1).ne' h

/-- On average over many steps, what is common is the sum of the squares of the weights, up to a rest that does not grow. It does not matter where one starts. -/
theorem average {P E : κ → ℝ} (pos : ∀ e, 0 ≤ P e) {τ : ℝ} (hτ : ∀ e f, e ≠ f → Complex.exp (((E e - E f) * τ : ℝ) * Complex.I) ≠ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) (s : ℝ), ∑ n ∈ Finset.range M, ‖common P E (n * τ - s)‖ ^ 2 ≤ M * ∑ e, P e ^ 2 + C := by
  classical
  set w : κ → κ → ℂ := fun e f => Complex.exp (((E e - E f) * τ : ℝ) * Complex.I) with hw
  refine ⟨∑ e, ∑ f, P e * P f * (2 / ‖w e f - 1‖), Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ => mul_nonneg (mul_nonneg (pos e) (pos f)) (div_nonneg zero_le_two (norm_nonneg _)), fun M s => ?_⟩
  set A : κ → κ → ℂ := fun e f => ∑ n ∈ Finset.range M, Complex.exp (((E e - E f) * (n * τ - s) : ℝ) * Complex.I) with hA
  have total : ((∑ n ∈ Finset.range M, ‖common P E (n * τ - s)‖ ^ 2 : ℝ) : ℂ) = ∑ e, ∑ f, ((P e * P f : ℝ) : ℂ) * A e f := by
    rw [Complex.ofReal_sum]
    simp only [square, hA, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
  have same : ∀ e, A e e = M := fun e => by simp [hA]
  have other : ∀ e f, e ≠ f → ‖A e f‖ ≤ 2 / ‖w e f - 1‖ := fun e f ne => by
    have split : A e f = Complex.exp ((-((E e - E f) * s) : ℝ) * Complex.I) * ∑ n ∈ Finset.range M, w e f ^ n := by
      rw [hA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hw, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have w1 : ‖w e f‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [split, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, geom_sum_eq (hτ e f ne), norm_div]
    gcongr
    calc _ ≤ ‖w e f ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, w1, one_pow, norm_one]; norm_num
  have bound : ∀ e f, (((P e * P f : ℝ) : ℂ) * A e f).re ≤ (if e = f then M * P e ^ 2 else 0) + P e * P f * (2 / ‖w e f - 1‖) := fun e f => by
    have pp := mul_nonneg (pos e) (pos f)
    rw [Complex.re_ofReal_mul]
    split_ifs with h
    · subst h
      rw [same, Complex.natCast_re]
      have := mul_nonneg pp (div_nonneg zero_le_two (norm_nonneg (w e e - 1)))
      nlinarith
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (other e f h)) pp
  have re := congrArg Complex.re total
  rw [Complex.ofReal_re] at re
  rw [re, Complex.re_sum]
  simp only [Complex.re_sum]
  calc _ ≤ ∑ e, ∑ f, ((if e = f then M * P e ^ 2 else 0) + P e * P f * (2 / ‖w e f - 1‖)) := Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => bound e f
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.mul_sum]

/-- One more moment can always be found. -/
theorem next {P E : κ → ℝ} (pos : ∀ e, 0 ≤ P e) (inj : Function.Injective E) {ε : ℝ} (hε : 0 < ε) (s : Finset ℝ) : ∃ t, ∀ r ∈ s, ‖common P E (t - r)‖ ^ 2 ≤ s.card * (∑ e, P e ^ 2 + ε) := by
  obtain ⟨τ, hτ⟩ := step inj
  obtain ⟨C, C0, hC⟩ := average pos hτ
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  have M0 : (0 : ℝ) < M := (div_nonneg C0 hε.le).trans_lt hM
  have CM : C ≤ M * ε := by rw [div_lt_iff₀ hε] at hM; exact hM.le
  by_contra no
  push_neg at no
  have big : ∀ t, ↑s.card * (∑ e, P e ^ 2 + ε) < ∑ r ∈ s, ‖common P E (t - r)‖ ^ 2 := fun t => by
    obtain ⟨r, hr, h⟩ := no t
    exact h.trans_le (Finset.single_le_sum (f := fun r => ‖common P E (t - r)‖ ^ 2) (fun _ _ => sq_nonneg _) hr)
  have ne : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr (by rintro rfl; simp at M0)
  have a := Finset.sum_lt_sum_of_nonempty ne fun n _ => big (n * τ)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_comm] at a
  have b : ∑ r ∈ s, ∑ n ∈ Finset.range M, ‖common P E (n * τ - r)‖ ^ 2 ≤ ∑ _r ∈ s, (M * ∑ e, P e ^ 2 + C) := Finset.sum_le_sum fun r _ => hC M r
  rw [Finset.sum_const, nsmul_eq_mul] at b
  have c : (s.card : ℝ) * (M * ∑ e, P e ^ 2 + C) ≤ s.card * (M * ∑ e, P e ^ 2 + M * ε) := by gcongr
  nlinarith

/-- **Many moments.** All energies are different. For every number `K` there are `K` times such that any two of the states have at most `(K - 1) * (∑ P² + ε)` in common, as a probability. -/
theorem many {P E : κ → ℝ} (pos : ∀ e, 0 ≤ P e) (inj : Function.Injective E) {ε : ℝ} (hε : 0 < ε) (K : ℕ) : ∃ t : ℕ → ℝ, ∀ i j, i < K → j < K → i ≠ j → ‖common P E (t i - t j)‖ ^ 2 ≤ ((K : ℝ) - 1) * (∑ e, P e ^ 2 + ε) := by
  have G : 0 ≤ ∑ e, P e ^ 2 + ε := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hε.le
  induction K with
  | zero => exact ⟨0, fun i _ hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ K ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := next pos inj hε ((Finset.range K).image t)
    have card : (((Finset.range K).image t).card : ℝ) ≤ K := by exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range K)
    have new : ∀ i < K, ‖common P E (u - t i)‖ ^ 2 ≤ K * (∑ e, P e ^ 2 + ε) := fun i hi =>
      (hu _ (Finset.mem_image_of_mem t (Finset.mem_range.mpr hi))).trans (by gcongr)
    refine ⟨Function.update t K u, fun i j hi hj ne => ?_⟩
    push_cast
    rw [add_sub_cancel_right]
    rcases (Nat.lt_succ_iff_lt_or_eq.mp hi) with hi | rfl
    · rcases (Nat.lt_succ_iff_lt_or_eq.mp hj) with hj | rfl
      · rw [Function.update_of_ne hi.ne, Function.update_of_ne hj.ne]
        exact (ht i j hi hj ne).trans (by gcongr; linarith)
      · rw [Function.update_of_ne hi.ne, Function.update_self, ← neg_sub, even]
        exact new i hi
    · rcases (Nat.lt_succ_iff_lt_or_eq.mp hj) with hj | rfl
      · rw [Function.update_self, Function.update_of_ne hj.ne]
        exact new j hj
      · exact absurd rfl ne

#print axioms even
#print axioms square
#print axioms step
#print axioms average
#print axioms next
#print axioms many
end Manytimes
