import ClockFlow.Reserve

/-! The distances may have arbitrarily large gaps. For N observed
scores the smallest can exceed the projected ceiling by at most
3 times the incident energy divided by N(1-q)². -/
noncomputable section
namespace ClockFlow.Prediction.Family
open Mirror Module Submodule Filter Topology
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (H : Family E ι q)

variable {H} {i : ι} {s : ℕ} {t : ℝ} {f : ℕ → ℕ}
    (o : H.stable i) (h : StrictMono f) (a : s+1 ≤ 2*f 0)
include o h a

theorem stable.total (p : 0 < H.loss i t s) (N : ℕ)
    (g : ∀ j < N, t ≤ H.score (f j) i) :
    H.reserve i t (2*f N-1)+(N:ℝ)*(1-q)^2 ≤ H.reserve i t s := by
  have u (j : ℕ) : s+1 ≤ 2*f j := by
    have z := h.monotone (Nat.zero_le j)
    omega
  have w {m j : ℕ} (x : s ≤ m) (y : m ≤ j) : H.reserve i t j ≤ H.reserve i t m :=
    div_le_div_of_nonneg_left (by positivity) (p.trans_le (o.dec t x)) (o.dec t y)
  induction N with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact w le_rfl (by omega)
  | succ N ih =>
    have z := u N
    have b : f N < f (N+1) := h (Nat.lt_succ_self N)
    have d : 2*f N-1+1 = 2*f N := by omega
    have e := o.debit d (g N (Nat.lt_succ_self _)) (p.trans_le (o.dec t (by omega)))
    have r := w (m := 2*f N-1+1) (j := 2*f (N+1)-1) (by omega) (by omega)
    rw [Nat.cast_succ]
    linarith [ih (fun j l => g j (by omega))]

theorem stable.finite_tests (N : ℕ) (g : ∀ j < N, t ≤ H.score (f j) i) :
    (N:ℝ)*(1-q)^2*(t-H.energy s i) ≤ 3*‖H.v i 0‖^2 := by
  have z := (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg (1-q)))
  by_cases w : t ≤ H.energy s i
  · exact (mul_nonpos_of_nonneg_of_nonpos z (sub_nonpos.mpr w)).trans (by positivity)
  have u : 0 ≤ ‖H.v i 0‖^2 := sq_nonneg _
  by_cases y : 0 < ‖H.v i 0‖^2
  · have v : ‖H.v i 0‖^2*(t-H.energy s i) ≤ H.loss i t s := by
      unfold loss
      linarith [H.budget_le i s]
    have p : 0 < H.loss i t s := (mul_pos y (sub_pos.mpr (lt_of_not_ge w))).trans_le v
    have d := o.total h a p N g
    have l : 0 ≤ H.reserve i t (2*f N-1) := by
      have e := h.monotone (Nat.zero_le N)
      exact div_nonneg (by positivity) (p.trans_le (o.dec t (by omega))).le
    have k := (le_div_iff₀ p).mp ((le_add_of_nonneg_left l).trans d)
    apply le_of_mul_le_mul_left _ y
    linarith only [mul_le_mul_of_nonneg_left v z,k]
  have b := le_of_not_gt y
  obtain _|N := N
  · simp
  have m := H.score_bound (show 2*f 0-1+1 = 2*f 0 by omega) i
  have l := pow_le_pow_left₀ (norm_nonneg _) (H.fit_le (2*f 0-1) i) 2
  unfold energy at *
  exfalso
  linarith [o.cost (2*f 0-1),g 0 (by omega),sq_nonneg ‖H.fit s i‖]

end ClockFlow.Prediction.Family
