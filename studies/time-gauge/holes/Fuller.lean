import Itself

/- **Order and law together.** The moments that the hole makes follow each other by an exact law. This page shows that they also have an order that can be read from what is outside the hole, up to small chances: in a later moment there is more outside. -/
namespace Fuller
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Ourtime Realclocks Emission ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ν : Type*} [Fintype ν]
variable {P : ℝ → ν → V →L[ℂ] V} {x : ν → ℝ} {Φ : V} {T r v : ℝ} {m : ℝ → ℝ}

/-- A part of a reading has size at most one. -/
theorem part_small {P : ν → V →L[ℂ] V} (h : Reading P) (n : ν) : ‖P n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← h.total w]
  exact Finset.single_le_sum (f := fun n => ‖P n w‖ ^ 2) (fun n _ => sq_nonneg _) (Finset.mem_univ n)

/-- Two angles of a dial that are at least `w` apart, also around the end of the dial, are at least `4 w` apart as directions. -/
theorem gap {a b w : ℝ} (w0 : 0 ≤ w) (h1 : w ≤ |a - b|) (h2 : |a - b| ≤ 1 - w) : 4 * w ≤ ‖turn (2 * Real.pi * a) - turn (2 * Real.pi * b)‖ := by
  have full : ∀ a, turn (2 * Real.pi * (a + 1)) = turn (2 * Real.pi * a) := fun a => by
    rw [mul_add, turn_add, mul_one, turn, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; rfl, Complex.exp_two_pi_mul_I, one_mul]
  rcases le_total |a - b| (1 / 2) with h | h
  · linarith [chord h]
  rcases le_total 0 (a - b) with s | s
  · rw [abs_of_nonneg s] at h h2
    have q : |a - (b + 1)| = 1 - (a - b) := by rw [abs_of_nonpos (by linarith)]; ring
    have := chord (a := a) (b := b + 1) (by rw [q]; linarith)
    rw [q, full] at this
    linarith
  · rw [abs_of_nonpos s] at h h2
    have q : |a + 1 - b| = 1 + (a - b) := by rw [abs_of_nonneg (by linarith)]; ring
    have := chord (a := a + 1) (b := b) (by rw [q]; linarith)
    rw [q, full] at this
    linarith

variable [Fact (0 < T)]

/-- What is outside is a reading in the universe without outside time as well. -/
theorem reading (h : ∀ t, 0 ≤ t → t < T → Reading (P t)) : Reading fun n => whole (T := T) fun t => P t n where
  apart n k hnk y z := by
    have small : ∀ n t, 0 ≤ t → t < T → ‖P t n‖ ≤ 1 := fun n t t0 tT => part_small (h t t0 tT) n
    refine every (p := fun y => ⟪whole (T := T) (fun t => P t n) y, whole (fun t => P t k) z⟫_ℂ = 0) (isClosed_eq (by fun_prop) (by fun_prop)) (fun f hf => ?_) y
    refine every (p := fun z => ⟪whole (T := T) (fun t => P t n) (as f), whole (fun t => P t k) z⟫_ℂ = 0) (isClosed_eq (by fun_prop) (by fun_prop)) (fun f' hf' => ?_) z
    beta_reduce
    rw [whole_as (small n) hf, whole_as (small k) hf', as_inner (by simpa using (bounded (small n)).pushed hf 0) (by simpa using (bounded (small k)).pushed hf' 0)]
    simp only [(h _ (Anyhow.when_mem _).1 (Anyhow.when_mem _).2).apart n k hnk, overall_const]
  whole y := by
    have small : ∀ n t, 0 ≤ t → t < T → ‖P t n‖ ≤ 1 := fun n t t0 tT => part_small (h t t0 tT) n
    refine every (p := fun y => ∑ n, whole (T := T) (fun t => P t n) y = y) (isClosed_eq (by fun_prop) (by fun_prop)) (fun f hf => ?_) y
    beta_reduce
    rw [Finset.sum_congr rfl fun n _ => whole_as (small n) hf, ← as_sum _ fun n => by simpa using (bounded (small n)).pushed hf 0]
    simp only [(h _ (Anyhow.when_mem _).1 (Anyhow.when_mem _).2).whole]

/-- The hand in the universe without outside time is the hand made from this reading. -/
theorem same_hand (h : ∀ t, 0 ≤ t → t < T → Reading (P t)) {f : ν → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (y : World (AddCircle T) V) : whole (fun t => Emission.hand (P t) f) y = Emission.hand (fun n => whole (T := T) fun t => P t n) f y := by
  have small : ∀ n t, 0 ≤ t → t < T → ‖P t n‖ ≤ 1 := fun n t t0 tT => part_small (h t t0 tT) n
  refine every (p := fun y => whole (T := T) (fun t => Emission.hand (P t) f) y = Emission.hand (fun n => whole (T := T) fun t => P t n) f y) (isClosed_eq (by fun_prop) (by fun_prop)) (fun k hk => ?_) y
  have hn : ∀ n, Held fun g : AddCircle T => P (Anyhow.when g) n (k g) := fun n => by simpa using (bounded (small n)).pushed hk 0
  have hs : ∀ n, Held fun g : AddCircle T => f n • P (Anyhow.when g) n (k g) := fun n => (hn n).smul _
  beta_reduce
  rw [whole_as (fun t t0 tT => (h t t0 tT).small hf) hk, hand_apply, Finset.sum_congr rfl fun n _ => by rw [whole_as (small n) hk, ← as_smul _ (hn n)], ← as_sum _ hs]
  simp only [hand_apply]

/-- **How sure the time is that is read off in a moment.** The hand goes round once. Let `y` be a state in which it points at the angle of the time `s`, up to `e`. Let `s` be at least `w` away from both ends of the stretch. Then the chance that the time read off differs from `s` by `w` or more is at most `(e T / (4 w))²`. -/
theorem sure (h : Steady P x Φ T m r v) {y : World (AddCircle T) V} {s w e : ℝ} (w0 : 0 < w) (s1 : w ≤ s) (s2 : s ≤ T - w) (near : ‖whole (fun t => dial (P t) x m T (2 * Real.pi / T)) y - turn (2 * Real.pi / T * s) • y‖ ≤ e) :
    ∑ n, (if w ≤ |read m T (x n) - s| then ‖whole (T := T) (fun t => P t n) y‖ ^ 2 else 0) ≤ (e * T / (4 * w)) ^ 2 := by
  have hT : 0 < T := Fact.out
  have R := reading h.reads
  have a := R.miss (fun n => turn (2 * Real.pi / T * read m T (x n))) (turn (2 * Real.pi / T * s)) y
  rw [← same_hand h.reads fun n => (turn_norm _).le] at a
  have b : ‖whole (fun t => dial (P t) x m T (2 * Real.pi / T)) y - turn (2 * Real.pi / T * s) • y‖ ^ 2 ≤ e ^ 2 := by gcongr
  have c : ∀ n, (4 * w / T) ^ 2 * (if w ≤ |read m T (x n) - s| then ‖whole (T := T) (fun t => P t n) y‖ ^ 2 else 0) ≤ ‖turn (2 * Real.pi / T * read m T (x n)) - turn (2 * Real.pi / T * s)‖ ^ 2 * ‖whole (T := T) (fun t => P t n) y‖ ^ 2 := fun n => by
    split_ifs with q
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have u := read_mem (m := m) hT (x n)
      have f : read m T (x n) / T - s / T = (read m T (x n) - s) / T := by ring
      have g := gap (a := read m T (x n) / T) (b := s / T) (w := w / T) (by positivity) (by rw [f, abs_div, abs_of_pos hT]; gcongr) (by
        rw [f, abs_div, abs_of_pos hT, div_le_iff₀ hT, sub_mul, div_mul_cancel₀ _ hT.ne', one_mul]
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
      rw [show 2 * Real.pi / T * read m T (x n) = 2 * Real.pi * (read m T (x n) / T) by ring, show 2 * Real.pi / T * s = 2 * Real.pi * (s / T) by ring, show 4 * w / T = 4 * (w / T) by ring]
      gcongr
    · rw [mul_zero]; positivity
  have d := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) => c n
  rw [← Finset.mul_sum] at d
  have p : (4 * w / T) ^ 2 * (∑ n, if w ≤ |read m T (x n) - s| then ‖whole (T := T) (fun t => P t n) y‖ ^ 2 else 0) ≤ e ^ 2 := d.trans (a.symm.le.trans b)
  have q : (e * T / (4 * w)) ^ 2 = e ^ 2 / (4 * w / T) ^ 2 := by field_simp
  rw [q, le_div_iff₀ (by positivity), mul_comm]
  exact p

/-- **In a later moment there is more outside.** Let the hand point at the time `s` in the state `y`, up to `e`, and at the later time `s'` in the state `y'`, up to `e'`. Let `s` and `s'` be at least `2 w` apart, and at least `w` away from both ends of the stretch. Look once at what is outside in the state `y`, and once in the state `y'`. Then the chance that there is not more outside in `y'` than in `y` is at most `(e T / (4 w))² + (e' T / (4 w))²`. -/
theorem more (h : Steady P x Φ T m r v) {y y' : World (AddCircle T) V} (one : ‖y‖ = 1) (one' : ‖y'‖ = 1) {s s' w e e' : ℝ} (w0 : 0 < w) (s1 : w ≤ s) (later : s + 2 * w ≤ s') (s2 : s' ≤ T - w) (near : ‖whole (fun t => dial (P t) x m T (2 * Real.pi / T)) y - turn (2 * Real.pi / T * s) • y‖ ≤ e) (near' : ‖whole (fun t => dial (P t) x m T (2 * Real.pi / T)) y' - turn (2 * Real.pi / T * s') • y'‖ ≤ e') :
    ∑ n, ∑ n', (if x n' ≤ x n then ‖whole (T := T) (fun t => P t n) y‖ ^ 2 * ‖whole (T := T) (fun t => P t n') y'‖ ^ 2 else 0) ≤ (e * T / (4 * w)) ^ 2 + (e' * T / (4 * w)) ^ 2 := by
  have hT : 0 < T := Fact.out
  have R := reading h.reads
  have a := sure h w0 s1 (by linarith) near
  have a' := sure h w0 (by linarith) s2 near'
  set p : ν → ℝ := fun n => ‖whole (T := T) (fun t => P t n) y‖ ^ 2 with hp
  set p' : ν → ℝ := fun n => ‖whole (T := T) (fun t => P t n) y'‖ ^ 2 with hp'
  have tp : ∑ n, p n = 1 := by rw [hp, R.total, one, one_pow]
  have tp' : ∑ n, p' n = 1 := by rw [hp', R.total, one', one_pow]
  have p0 : ∀ n, 0 ≤ p n := fun n => sq_nonneg _
  have p0' : ∀ n, 0 ≤ p' n := fun n => sq_nonneg _
  have c : ∀ n n', (if x n' ≤ x n then p n * p' n' else 0) ≤ (if w ≤ |read m T (x n) - s| then p n else 0) * p' n' + p n * (if w ≤ |read m T (x n') - s'| then p' n' else 0) := fun n n' => by
    have k := mul_nonneg (p0 n) (p0' n')
    by_cases q : x n' ≤ x n
    · have mono := read_mono (m := m) hT q
      rw [if_pos q]
      by_cases u : w ≤ |read m T (x n) - s|
      · rw [if_pos u]
        have : 0 ≤ p n * (if w ≤ |read m T (x n') - s'| then p' n' else 0) := mul_nonneg (p0 n) (by split_ifs; exacts [p0' n', le_rfl])
        linarith
      · push_neg at u
        have u' : w ≤ |read m T (x n') - s'| := by
          by_contra z
          push_neg at z
          linarith [(abs_lt.mp u).2, (abs_lt.mp z).1]
        rw [if_pos u']
        have : 0 ≤ (if w ≤ |read m T (x n) - s| then p n else 0) * p' n' := mul_nonneg (by split_ifs; exacts [p0 n, le_rfl]) (p0' n')
        linarith
    · rw [if_neg q]
      exact add_nonneg (mul_nonneg (by split_ifs; exacts [p0 n, le_rfl]) (p0' n')) (mul_nonneg (p0 n) (by split_ifs; exacts [p0' n', le_rfl]))
  calc _ ≤ ∑ n, ∑ n', ((if w ≤ |read m T (x n) - s| then p n else 0) * p' n' + p n * (if w ≤ |read m T (x n') - s'| then p' n' else 0)) := Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun n' _ => c n n'
    _ = (∑ n, if w ≤ |read m T (x n) - s| then p n else 0) * ∑ n', p' n' + (∑ n, p n) * ∑ n', if w ≤ |read m T (x n') - s'| then p' n' else 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul_sum]
    _ ≤ _ := by rw [tp, tp', mul_one, one_mul]; exact add_le_add a a'

/-- **Order and law for the moments that a hole makes by itself.** The emission is as in `Steady`, and the hand goes round once in the stretch `T`. Let `δ = 2π √v / (r T)` be its error, `(K - 1) δ < 1`, and `e = (4 (K - 1) + 1) δ + 2 / √K`. Then for the moments that are made from the hand of the hole alone:

* The movement takes the moment of the time `s` exactly to the moment of the time `s + t`.
* Let `s'` be later than `s` by at least `2 w`, and let both be at least `w` away from the ends of the stretch. If one looks once at what is outside in the moment of `s` and once in the moment of `s'`, then there is more outside in the moment of `s'`, except for a chance of at most `2 (e T / (4 w))²`.

So the direction in which the movement goes is the direction in which the radiation grows. The order is only sure for moments that are far enough apart. -/
theorem both (h : Steady P x Φ T m r v) {K : ℕ} (hK : K ≠ 0) (runs : 2 * Real.pi / T ≠ 0) (round : ∃ k : ℤ, 2 * Real.pi / T * T = 2 * Real.pi * k) {δ e : ℝ} (hδ : δ = |2 * Real.pi / T| * √v / r) (fits : (K - 1) * δ < 1) (he : e = (4 * (K - 1) + 1) * δ + 2 / √K) :
    (∀ s t, slide t ((Itself.good h runs round).moment K (2 * Real.pi / T * s)) = (Itself.good h runs round).moment K (2 * Real.pi / T * (s + t))) ∧
    ∀ s s' w, 0 < w → w ≤ s → s + 2 * w ≤ s' → s' ≤ T - w →
      ∑ n, ∑ n', (if x n' ≤ x n then ‖whole (T := T) (fun t => P t n) ((Itself.good h runs round).moment K (2 * Real.pi / T * s))‖ ^ 2 * ‖whole (T := T) (fun t => P t n') ((Itself.good h runs round).moment K (2 * Real.pi / T * s'))‖ ^ 2 else 0) ≤ 2 * (e * T / (4 * w)) ^ 2 := by
  obtain ⟨-, -, -, a4, a5, -⟩ := Itself.alone h runs round hK hδ fits
  subst hδ he
  refine ⟨fun s t => by rw [a4, mul_add], fun s s' w w0 s1 l s2 => ?_⟩
  exact (more h ((Itself.good h runs round).moment_norm hK fits _) ((Itself.good h runs round).moment_norm hK fits _) w0 s1 l s2 (a5 _) (a5 _)).trans_eq (two_mul _).symm

#print axioms part_small
#print axioms gap
#print axioms reading
#print axioms same_hand
#print axioms sure
#print axioms more
#print axioms both
end Fuller
