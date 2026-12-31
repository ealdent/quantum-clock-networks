import Speedlimit
import Samepitch

/- **A rate is bounded by the changes, if no part of it turns too fast.** The numbers `m j` change at rates that are sums of terms, and each term turns at a speed of its own. Suppose that during a long time neither the `m j` nor the terms change much. Then the whole rate in the middle of this time is small (`now`). The bound is a fixed number times the changes. It depends on the largest speed, but not on the number of the terms and not on the distances between their speeds. `after` is `Samepitch.quiet_group` for a time that does not begin at zero. -/
namespace Ratebound
open OneTime (turn turn_norm turn_add)
open Standstill Samepitch Speedlimit

variable {J α : Type*} [Fintype J] {A : Finset α} {m : J → ℝ → ℂ} {y : J → α → ℝ → ℂ} {q : J → α → ℂ} {ν : α → ℝ}

/-- The rate of `m j` at the time `t`. -/
noncomputable def rate (A : Finset α) (y : J → α → ℝ → ℂ) (q : J → α → ℂ) (ν : α → ℝ) (j : J) (t : ℝ) : ℂ := ∑ a ∈ A, q j a * turn (ν a * t) * y j a t

omit [Fintype J] in
/-- One path, without what the terms at the time `c` would do to it. -/
theorem left_moves (moves : ∀ j t, HasDerivAt (m j) (rate A y q ν j t) t) (c : ℝ) (j : J) (x : ℝ) :
    HasDerivAt (fun x => m j (c + x) - m j (c - x) - ∑ a ∈ A, q j a * turn (ν a * c) * y j a c * (total (ν a) x - total (ν a) (-x)))
      (∑ a ∈ A, (q j a * turn (ν a * (c + x)) * (y j a (c + x) - y j a c) + q j a * turn (ν a * (c - x)) * (y j a (c - x) - y j a c))) x := by
  have d1 : HasDerivAt (fun x => m j (c + x)) (rate A y q ν j (c + x)) x := by
    simpa using (moves j (c + x)).comp_const_add c x
  have d2 : HasDerivAt (fun x => m j (c - x)) (-rate A y q ν j (c - x)) x := by
    simpa using (moves j (c - x)).comp_const_sub c x
  have d3 : HasDerivAt (fun x => ∑ a ∈ A, q j a * turn (ν a * c) * y j a c * (total (ν a) x - total (ν a) (-x))) (∑ a ∈ A, q j a * turn (ν a * c) * y j a c * (turn (ν a * x) + turn (ν a * -x))) x := by
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.const_mul _ ?_
    have b : HasDerivAt (fun x => total (ν a) (-x)) (-turn (ν a * -x)) x := by simpa using (total_moves (ν a) (-x)).scomp x (hasDerivAt_neg x)
    simpa using (total_moves (ν a) x).sub b
  refine ((d1.sub d2).sub d3).congr_deriv ?_
  rw [rate, rate, sub_neg_eq_add, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show ν a * (c + x) = ν a * c + ν a * x by ring, show ν a * (c - x) = ν a * c + ν a * -x by ring, turn_add, turn_add]
  ring

/-- **The change over a short or long time around `c` is what the terms at the time `c` do in this time**, up to the changes of the terms. -/
theorem around (moves : ∀ j t, HasDerivAt (m j) (rate A y q ν j t) t) (q1 : ∀ j a, ‖q j a‖ ≤ 1) {c x Y : ℝ} (x0 : 0 ≤ x)
    (calm : ∀ t, c - x ≤ t → t ≤ c + x → ∑ a ∈ A, ∑ j, ‖y j a t - y j a c‖ ≤ Y) :
    ∑ j, ‖m j (c + x) - m j (c - x) - ∑ a ∈ A, q j a * turn (ν a * c) * y j a c * sweep (ν a) x‖ ≤ 2 * Y * x := by
  set F : J → ℝ → ℂ := fun j x => m j (c + x) - m j (c - x) - ∑ a ∈ A, q j a * turn (ν a * c) * y j a c * (total (ν a) x - total (ν a) (-x)) with hF
  choose u u1 hu using fun j => phase (F j x)
  have term : ∀ (j : J) (a : α) (s t : ℝ), ‖q j a * turn s * (y j a t - y j a c)‖ ≤ ‖y j a t - y j a c‖ := fun j a s t => by
    rw [norm_mul, norm_mul, turn_norm, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (q1 j a)
  have bound : ∀ z ∈ Set.Ico 0 x, ‖∑ j, u j * ∑ a ∈ A, (q j a * turn (ν a * (c + z)) * (y j a (c + z) - y j a c) + q j a * turn (ν a * (c - z)) * (y j a (c - z) - y j a c))‖ ≤ 2 * Y := fun z hz => by
    have a1 := calm (c + z) (by linarith [hz.1]) (by linarith [hz.2])
    have a2 := calm (c - z) (by linarith [hz.2]) (by linarith [hz.1])
    refine le_trans ?_ (show ∑ a ∈ A, ∑ j, ‖y j a (c + z) - y j a c‖ + ∑ a ∈ A, ∑ j, ‖y j a (c - z) - y j a c‖ ≤ 2 * Y by linarith)
    rw [← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, u1, one_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_add_le _ _).trans (add_le_add (term _ _ _ _) (term _ _ _ _)))
  have far := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun z => ∑ j, u j * F j z) (a := 0) (b := x) (fun z _ => (HasDerivAt.fun_sum fun j _ => (left_moves moves c j z).const_mul (u j)).hasDerivWithinAt) bound x (Set.right_mem_Icc.mpr x0)
  have z0 : ∑ j, u j * F j 0 = 0 := Finset.sum_eq_zero fun j _ => by simp [hF]
  have e : ((∑ j, ‖F j x‖ : ℝ) : ℂ) = ∑ j, u j * F j x := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => (hu j).symm
  simp only [z0, sub_zero] at far
  rw [← e, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at far
  exact far

/-- **The whole rate at the time `c` is bounded by the changes around this time.** No term turns faster than `H`. The `m j` change by at most `X` between any two times, and the terms by at most `Y`, all of them together. Then the rate is at most `20 H X + 30 Y`, up to a part `δ` of the size `S` of the terms. The time `x` that is needed on both sides of `c` depends only on `H` and `δ`. -/
theorem now {H δ : ℝ} (H0 : 0 < H) (δ0 : 0 < δ) : ∃ x : ℝ, 0 < x ∧ ∀ {J α : Type*} [Fintype J] {A : Finset α} {m : J → ℝ → ℂ} {y : J → α → ℝ → ℂ} {q : J → α → ℂ} {ν : α → ℝ},
    (∀ j t, HasDerivAt (m j) (rate A y q ν j t) t) → (∀ j a, ‖q j a‖ ≤ 1) → (∀ a ∈ A, |ν a| ≤ H) → ∀ {c X Y S : ℝ},
    (∀ t t', c - x ≤ t → t ≤ c + x → c - x ≤ t' → t' ≤ c + x → ∑ j, ‖m j t - m j t'‖ ≤ X) → (∀ t, c - x ≤ t → t ≤ c + x → ∑ a ∈ A, ∑ j, ‖y j a t - y j a c‖ ≤ Y) → ∑ a ∈ A, ∑ j, ‖y j a c‖ ≤ S →
    ∑ j, ‖rate A y q ν j c‖ ≤ 20 * H * X + 30 * Y + δ * S := by
  obtain ⟨N, hN⟩ := few_readings H0 δ0
  have t0 := tick_pos H0
  refine ⟨(N + 1 : ℕ) * tick H, by positivity, fun {J α _ A m y q ν} moves q1 slow {c X Y S} hX hY hS => ?_⟩
  have x0 : 0 ≤ ((N + 1 : ℕ) : ℝ) * tick H := by positivity
  have X0 : 0 ≤ X := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hX c c (by linarith) (by linarith) (by linarith) (by linarith))
  have Y0 : 0 ≤ Y := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hY c (by linarith) (by linarith))
  have inside : ∀ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * tick H ≤ (N + 1 : ℕ) * tick H := fun n hn => by
    have : n + 1 ≤ N + 1 := by have := Finset.mem_range.mp hn; omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) t0.le
  let z : ℕ → ℝ := fun n => (n + 1 : ℕ) * tick H
  have z0 : ∀ n, 0 ≤ z n := fun n => by positivity
  let D : J → ℕ → ℂ := fun j n => m j (c + z n) - m j (c - z n)
  let V : J → ℕ → ℂ := fun j n => ∑ a ∈ A, q j a * turn (ν a * c) * y j a c * sweep (ν a) (z n)
  have split : ∀ j, rate A y q ν j c = ∑ a ∈ A, q j a * turn (ν a * c) * y j a c * (1 - ∑ n ∈ Finset.range N, (weight H n : ℂ) * sweep (ν a) (z n)) + ∑ n ∈ Finset.range N, (weight H n : ℂ) * (D j n - (D j n - V j n)) := fun j => by
    simp only [sub_sub_cancel, V, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range N), rate]
    have e : ∑ a ∈ A, ∑ n ∈ Finset.range N, q j a * turn (ν a * c) * y j a c * ((weight H n : ℂ) * sweep (ν a) (z n)) = ∑ a ∈ A, ∑ n ∈ Finset.range N, (weight H n : ℂ) * (q j a * turn (ν a * c) * y j a c * sweep (ν a) (z n)) := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => by ring
    rw [e]; ring
  have one : ∀ j, ‖rate A y q ν j c‖ ≤ ∑ a ∈ A, δ * ‖y j a c‖ + ∑ n ∈ Finset.range N, |weight H n| * (‖D j n‖ + ‖D j n - V j n‖) := fun j => by
    rw [split j]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)))
    · rw [norm_mul, norm_mul, norm_mul, turn_norm, mul_one, mul_comm δ]
      exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (q1 j a)) (hN _ (slow a ha)) (norm_nonneg _) (norm_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
  have each : ∀ n ∈ Finset.range N, ∑ j, |weight H n| * (‖D j n‖ + ‖D j n - V j n‖) ≤ |weight H n| * X + 2 * Y * (|weight H n| * ((n + 1 : ℕ) * tick H)) := fun n hn => by
    have le := inside n hn
    have a1 := hX (c + z n) (c - z n) (by linarith [z0 n]) (by simp only [z]; linarith) (by simp only [z]; linarith) (by linarith [z0 n])
    have a2 := around moves q1 (z0 n) (Y := Y) fun t l r => hY t (by simp only [z] at l; linarith) (by simp only [z] at r; linarith)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (add_le_add a1 a2) (abs_nonneg _)).trans (le_of_eq ?_)
    simp only [z]; ring
  refine (Finset.sum_le_sum fun j _ => one j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm (t := A), Finset.sum_comm (t := Finset.range N)]
  have p1 : ∑ a ∈ A, ∑ j, δ * ‖y j a c‖ ≤ δ * S := by
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hS δ0.le
  have p2 := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at p2
  have w1 := mul_le_mul_of_nonneg_right (weight_sum H0 N) X0
  have w2 := mul_le_mul_of_nonneg_left (weight_count H0 N) (show 0 ≤ 2 * Y by linarith)
  linarith

/-- **The part that does not turn is bounded by the changes after the time `c`.** The other terms turn at least at the speed `γ`. Their speeds can be as near to each other as they like. -/
theorem after (moves : ∀ j t, HasDerivAt (m j) (rate A y q ν j t) t) (q1 : ∀ j a, ‖q j a‖ ≤ 1) (some_ : 0 ∈ A.image ν) {γ : ℝ} (γ0 : 0 < γ) (gap : ∀ a ∈ A, ν a ≠ 0 → γ ≤ |ν a|) {c x X Y S : ℝ} (x0 : 0 < x)
    (hX : ∑ j, ‖m j (c + x) - m j c‖ ≤ X) (hY : ∀ t, c ≤ t → t ≤ c + x → ∑ a ∈ A, ∑ j, ‖y j a t - y j a c‖ ≤ Y) (hS : ∑ a ∈ A, ∑ j, ‖y j a c‖ ≤ S) :
    ∑ j, ‖∑ a ∈ A.filter (fun a => ν a = 0), q j a * y j a c‖ ≤ Y + (X + 2 * (S / γ)) / x := by
  have k := quiet_group (Y := Y) (T := x) (A := A) (v₀ := 0) (m := fun j t => m j (c + t)) (y := fun j a t => y j a (c + t)) (q := fun j a => q j a * turn (ν a * c)) (ν := ν) some_ (fun j t => ?_) (fun j a => ?_) γ0 (fun a ha ne => by rw [sub_zero]; exact gap a ha ne) x0 fun t t0 tx => ?_
  · have e : ∀ j, group A (fun j a t => y j a (c + t)) (fun j a => q j a * turn (ν a * c)) ν j 0 0 = ∑ a ∈ A.filter (fun a => ν a = 0), q j a * y j a c := fun j => Finset.sum_congr rfl fun a ha => by
      simp only [(Finset.mem_filter.mp ha).2, zero_mul, turn_zero, mul_one, add_zero]
    simp only [e, add_zero] at k
    refine k.trans (add_le_add_left (div_le_div_of_nonneg_right (add_le_add hX (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hS γ0.le) zero_le_two)) x0.le) _)
  · refine ((moves j (c + t)).comp_const_add c t).congr_deriv ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show ν a * (c + t) = ν a * t + ν a * c by ring, turn_add]
    ring
  · rw [norm_mul, turn_norm, mul_one]; exact q1 j a
  · rw [abs_zero, zero_mul, zero_add]
    simp only [add_zero]
    exact hY (c + t) (by linarith) (by linarith)

#print axioms left_moves
#print axioms around
#print axioms now
#print axioms after
end Ratebound
