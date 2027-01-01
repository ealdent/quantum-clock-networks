import Anyhow
import Foretold

/- **Time in our own universe.** This puts the results together. Only things are used that can be said of the universe that we live in, for the stretch of history that has been seen. The universe may change in an outside time in any way, or not at all. The clocks may differ from each other and may be imperfect, and they only have to work in the states that really occur. -/
namespace Ourtime
open scoped InnerProductSpace ComplexConjugate
open Overall Histories Accord OneTime ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- **What we know of our universe.** The state `Φ` of the whole may be taken after everything that is known has been taken into account. `U t Φ` is the state at the outside time `t`, for `t` from `0` to `T`, and nothing is said about other times. Nothing is said about how `U` depends on `t`: the law may change, and it may jump. There are `N` clocks with hands `a i`, which turn at the rate `ω`, a whole number of times in the stretch.

* `calm`: the common hand can nearly be exchanged with its opposite. For different parts of the world `κ = 1 / N` always does (`Accord.mean_calm`), and if every hand is a true reading, then `κ = 0` does (`readings`).
* `full`: each clock always shows something.
* `differ`: at each time the readings of two clocks differ by a mean square of at most `D` on average over the pairs. This is measured.
* `foretold`: suppose the common hand has been read, once or up to `n` times, at the time `s`. Then the reading at the time `t` is the reading at `s` turned on by `ω (t - s)`, up to `ε`. This is measured. -/
structure Known (U : ℝ → V ≃ₗᵢ[ℂ] V) (a : ι → V →L[ℂ] V) (Φ : V) (T ω κ D ε : ℝ) (n : ℕ) [CompleteSpace V] : Prop where
  one : ‖Φ‖ = 1
  small : ∀ i, ‖a i‖ ≤ 1
  calm : ∀ v, ‖adjoint (mean a) v‖ ^ 2 ≤ ‖mean a v‖ ^ 2 + κ * ‖v‖ ^ 2
  full : ∀ t, 0 ≤ t → t < T → ∀ i, ‖a i (U t Φ)‖ = 1
  differ : ∀ t, 0 ≤ t → t < T → Scatter.scatter a (U t Φ) ≤ D
  foretold : ∀ j < n, ∀ s t, 0 ≤ s → s < T → 0 ≤ t → t < T →
    ‖mean a (U t ((U s).symm ((mean a ^ j) (U s Φ)))) - turn (ω * (t - s)) • U t ((U s).symm (mean a ((mean a ^ j) (U s Φ))))‖ ≤ ε
  runs : ω ≠ 0
  round : ∃ m : ℤ, ω * T = 2 * Real.pi * m

variable {T ω κ D ε : ℝ} [Fact (0 < T)] {U : ℝ → V ≃ₗᵢ[ℂ] V} {a : ι → V →L[ℂ] V} {Φ : V}

/-- The seen stretch of the history, on a circle of length `T`. -/
noncomputable def lived (U : ℝ → V ≃ₗᵢ[ℂ] V) : AddCircle T → V ≃ₗᵢ[ℂ] V := fun g => U (Anyhow.when g)

/-- The movement in the universe without change. -/
noncomputable def move (U : ℝ → V ≃ₗᵢ[ℂ] V) (t : ℝ) : World (AddCircle T) V →ₗᵢ[ℂ] World (AddCircle T) V := (Anyhow.go (lived U) (t : AddCircle T)).toLinearIsometry

/-- The state of the universe without change: the seen history as one state. -/
noncomputable def all (U : ℝ → V ≃ₗᵢ[ℂ] V) (Φ : V) : World (AddCircle T) V := Anyhow.still (lived U) Φ

/-- A length can be bounded from below at each time. -/
theorem as_ge {G : Type*} [AddCommGroup G] {f : G → V} (hf : Held f) {r : ℝ} (h : ∀ t, r ≤ ‖f t‖ ^ 2) : r ≤ ‖as f‖ ^ 2 := by
  have e : ∀ t, ⟪f t, f t⟫_ℂ + (-r : ℂ) = ((‖f t‖ ^ 2 - r : ℝ) : ℂ) := fun t => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have l : Limited fun _ : G => (-r : ℂ) := ⟨_, fun _ => le_rfl⟩
  have p := overall_pos (f := fun t => ⟪f t, f t⟫_ℂ + (-r : ℂ)) (by
    obtain ⟨C, hC⟩ := hf.inner hf
    exact ⟨C + ‖(-r : ℂ)‖, fun t => (norm_add_le _ _).trans (by gcongr; exact hC t)⟩) fun t => by
      beta_reduce
      rw [e, Complex.ofReal_re]; linarith [h t]
  rw [overall_add (hf.inner hf) l, overall_const, Complex.add_re, ← as_sq hf] at p
  simp at p
  linarith

theorem as_le {G : Type*} [AddCommGroup G] {f : G → V} {r : ℝ} (r0 : 0 ≤ r) (h : ∀ t, ‖f t‖ ≤ r) : ‖as f‖ ≤ r := by
  have hf : Held f := ⟨r, h⟩
  refine le_of_sq_le_sq ?_ r0
  rw [as_sq hf]
  refine (Complex.re_le_norm _).trans (overall_le fun t => (norm_inner_le_norm _ _).trans ?_)
  have := h t
  nlinarith [norm_nonneg (f t)]

theorem as_sub {G : Type*} [AddCommGroup G] {f g : G → V} (hf : Held f) (hg : Held g) : as (fun t => f t - g t) = as f - as g := by
  have h : Held fun t => (-1 : ℂ) • g t := hg.smul (-1)
  calc as (fun t => f t - g t) = as fun t => f t + (-1 : ℂ) • g t := by simp only [neg_one_smul, sub_eq_add_neg]
    _ = as f + (-1 : ℂ) • as g := by rw [as_add hf h, as_smul _ hg]
    _ = _ := by rw [neg_one_smul, sub_eq_add_neg]

variable [CompleteSpace V]

/-- If a hand can nearly be exchanged with its opposite at each time, then also in each history. The hand may be another operator at each time. -/
theorem push_calm {G : Type*} [AddCommGroup G] {B : G → V →L[ℂ] V} (hB : Held B) {κ : ℝ} (calm : ∀ t v, ‖adjoint (B t) v‖ ^ 2 ≤ ‖B t v‖ ^ 2 + κ * ‖v‖ ^ 2) (x : World G V) : ‖adjoint (push 0 B) x‖ ^ 2 ≤ ‖push 0 B x‖ ^ 2 + κ * ‖x‖ ^ 2 := by
  refine every (p := fun x => ‖adjoint (push 0 B) x‖ ^ 2 ≤ ‖push 0 B x‖ ^ 2 + κ * ‖x‖ ^ 2) (isClosed_le (by fun_prop) (by fun_prop)) (fun f hf => ?_) x
  have h1 : Held fun t => adjoint (B t) (f t) := by simpa using hB.star.pushed hf 0
  have h2 : Held fun t => B t (f t) := by simpa using hB.pushed hf 0
  beta_reduce
  rw [push_star hB, push_as hB.star hf, push_as hB hf]
  simp only [sub_zero]
  rw [as_sq h1, as_sq h2, as_sq hf]
  have l1 := h1.inner h1
  have l2 := h2.inner h2
  have l3 := hf.inner hf
  have c : Limited fun t => (κ : ℂ) * ⟪f t, f t⟫_ℂ := by obtain ⟨C, hC⟩ := l3; exact ⟨‖(κ : ℂ)‖ * C, fun t => by rw [norm_mul]; gcongr; exact hC t⟩
  have d : Limited fun t => (-1 : ℂ) * ⟪adjoint (B t) (f t), adjoint (B t) (f t)⟫_ℂ := by obtain ⟨C, hC⟩ := l1; exact ⟨C, fun t => by rw [norm_mul, norm_neg, norm_one, one_mul]; exact hC t⟩
  have b : Limited fun t => ⟪B t (f t), B t (f t)⟫_ℂ + (κ : ℂ) * ⟪f t, f t⟫_ℂ := by obtain ⟨C, hC⟩ := l2; obtain ⟨C', hC'⟩ := c; exact ⟨C + C', fun t => (norm_add_le _ _).trans (add_le_add (hC t) (hC' t))⟩
  have p := overall_pos (f := fun t => (⟪B t (f t), B t (f t)⟫_ℂ + (κ : ℂ) * ⟪f t, f t⟫_ℂ) + (-1 : ℂ) * ⟪adjoint (B t) (f t), adjoint (B t) (f t)⟫_ℂ) (by obtain ⟨C, hC⟩ := b; obtain ⟨C', hC'⟩ := d; exact ⟨C + C', fun t => (norm_add_le _ _).trans (add_le_add (hC t) (hC' t))⟩) fun t => by
    have q := calm t (f t)
    have s : ∀ x : V, ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x => by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    beta_reduce
    rw [s, s, s, show ((‖B t (f t)‖ ^ 2 : ℝ) : ℂ) + (κ : ℂ) * ((‖f t‖ ^ 2 : ℝ) : ℂ) + (-1 : ℂ) * ((‖adjoint (B t) (f t)‖ ^ 2 : ℝ) : ℂ) = ((‖B t (f t)‖ ^ 2 + κ * ‖f t‖ ^ 2 - ‖adjoint (B t) (f t)‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    exact sub_nonneg.mpr q
  rw [overall_add b d, overall_add l2 c, overall_smul _ l3, overall_smul _ l1, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, neg_one_mul, Complex.neg_re] at p
  linarith

theorem thing_calm {G : Type*} [AddCommGroup G] {M : V →L[ℂ] V} {κ : ℝ} (calm : ∀ v, ‖adjoint M v‖ ^ 2 ≤ ‖M v‖ ^ 2 + κ * ‖v‖ ^ 2) (x : World G V) : ‖adjoint (thing G M) x‖ ^ 2 ≤ ‖thing G M x‖ ^ 2 + κ * ‖x‖ ^ 2 :=
  push_calm (held_const M) (fun _ => calm) x

/-- **True readings.** Suppose that all hands and their opposites can be exchanged with each other. This is so if every hand is made from a number that the clock shows, and the clocks can be read together. Then the common hand can be exchanged with its opposite, and `κ = 0`. -/
theorem readings (free : ∀ i j, a i * adjoint (a j) = adjoint (a j) * a i) (v : V) : ‖adjoint (mean a) v‖ ^ 2 ≤ ‖mean a v‖ ^ 2 + 0 * ‖v‖ ^ 2 := by
  have c : mean a * adjoint (mean a) = adjoint (mean a) * mean a := by
    simp only [mean, map_smulₛₗ, map_sum, smul_mul_smul_comm, Finset.sum_mul_sum, free]
    rw [mul_comm]
    congr 1
    exact Finset.sum_comm
  have e : ⟪adjoint (mean a) v, adjoint (mean a) v⟫_ℂ = ⟪mean a v, mean a v⟫_ℂ := by
    rw [adjoint_inner_left, ← ContinuousLinearMap.mul_apply, c, ContinuousLinearMap.mul_apply, adjoint_inner_right]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have : ‖adjoint (mean a) v‖ ^ 2 = ‖mean a v‖ ^ 2 := by exact_mod_cast e
  rw [this, zero_mul, add_zero]

omit [Fintype ι] [CompleteSpace V] in
theorem clock_bound (ω : ℝ) : Held fun g : AddCircle T => turn (ω * Anyhow.when g) • (1 : V →L[ℂ] V) := ⟨1, fun g => by
  rw [norm_smul, turn_norm, one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp⟩

/-- The hand that shows the outside time itself. No thing in the universe has to be such a hand. -/
noncomputable def clock (ω : ℝ) : World (AddCircle T) V →L[ℂ] World (AddCircle T) V := push 0 fun g => turn (ω * Anyhow.when g) • (1 : V →L[ℂ] V)

omit [CompleteSpace V] in
theorem clock_small (ω : ℝ) : ‖clock (T := T) (V := V) ω‖ ≤ 1 := push_small (fun g => by
  rw [norm_smul, turn_norm, one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp) 0

omit [CompleteSpace V] in
theorem clock_held (ω : ℝ) {f : AddCircle T → V} (hf : Held f) : Held fun g => turn (ω * Anyhow.when g) • f g := by simpa using (clock_bound (T := T) (V := V) ω).pushed hf 0

omit [CompleteSpace V] in
theorem clock_as (ω : ℝ) {f : AddCircle T → V} (hf : Held f) : clock ω (as f) = as fun g => turn (ω * Anyhow.when g) • f g := by
  rw [clock, push_as (clock_bound ω) hf]
  simp

omit [CompleteSpace V] in
/-- What a thing `B` with another operator at each time is, seen from another moment. -/
theorem seen_as (U : ℝ → V ≃ₗᵢ[ℂ] V) {B : AddCircle T → V →L[ℂ] V} (hB : Held B) (s : ℝ) {f : AddCircle T → V} (hf : Held f) :
    move U (-s) (push 0 B (move U s (as f))) = as fun g => lived U g ((lived U (g + (s : AddCircle T))).symm (B (g + (s : AddCircle T)) (lived U (g + (s : AddCircle T)) ((lived U g).symm (f g))))) := by
  have h1 := Anyhow.shift_held (lived U) (s : AddCircle T) hf
  have h2 : Held fun g => B g (lived U g ((lived U (g - (s : AddCircle T))).symm (f (g - (s : AddCircle T))))) := by simpa using hB.pushed h1 0
  show Anyhow.go (lived U) ((-s : ℝ) : AddCircle T) (push 0 B (Anyhow.go (lived U) (s : AddCircle T) (as f))) = _
  rw [Anyhow.go_as _ _ hf, push_as hB h1]
  simp only [sub_zero]
  rw [Anyhow.go_as _ _ h2]
  refine congrArg as (funext fun g => ?_)
  rw [show g - ((-s : ℝ) : AddCircle T) = g + (s : AddCircle T) by rw [AddCircle.coe_neg]; abel, add_sub_cancel_right]

omit [CompleteSpace V] in
/-- The outside time is not disturbed by any reading, at any time. -/
theorem clock_free (U : ℝ → V ≃ₗᵢ[ℂ] V) {B : AddCircle T → V →L[ℂ] V} (hB : Held B) (ω s : ℝ) (v : World (AddCircle T) V) :
    clock ω (move U (-s) (push 0 B (move U s v))) = move U (-s) (push 0 B (move U s (clock ω v))) := by
  refine every (p := fun v => clock ω (move U (-s) (push 0 B (move U s v))) = move U (-s) (push 0 B (move U s (clock ω v)))) (isClosed_eq ?_ ?_) (fun f hf => ?_) v
  · exact (clock ω).continuous.comp ((move U (-s)).continuous.comp ((push 0 B).continuous.comp (move U s).continuous))
  · exact (move U (-s)).continuous.comp ((push 0 B).continuous.comp ((move U s).continuous.comp (clock ω).continuous))
  beta_reduce
  have h1 := Anyhow.shift_held (lived U) (s : AddCircle T) hf
  have h2 : Held fun g => B g (lived U g ((lived U (g - (s : AddCircle T))).symm (f (g - (s : AddCircle T))))) := by simpa using hB.pushed h1 0
  have h3 := Anyhow.shift_held (lived U) ((-s : ℝ) : AddCircle T) h2
  have h4 : Held fun g => lived U g ((lived U (g + (s : AddCircle T))).symm (B (g + (s : AddCircle T)) (lived U (g + (s : AddCircle T)) ((lived U g).symm (f g))))) := by
    convert h3 using 2 with g
    rw [show g - ((-s : ℝ) : AddCircle T) = g + (s : AddCircle T) by rw [AddCircle.coe_neg]; abel, add_sub_cancel_right]
  rw [seen_as U hB s hf, clock_as ω h4, clock_as ω hf, seen_as U hB s (clock_held ω hf)]
  simp only [map_smul]

theorem Known.reliable [Nonempty ι] {n : ℕ} (h : Known U a Φ T ω κ D ε n) (hε : 0 ≤ ε) : Foretold.Reliable (move (T := T) U) (mean fun i => thing (AddCircle T) (a i)) ω (all (T := T) U Φ) κ (D / 2) ε n := by
  obtain ⟨m, hm⟩ := h.round
  have held := Anyhow.history_held (G := AddCircle T) (lived U) Φ
  have small' : ∀ i, ‖thing (AddCircle T) (a i)‖ ≤ 1 := fun i => (thing_norm (a i)).trans_le (h.small i)
  have hB : ∀ B : V →L[ℂ] V, Held fun g : AddCircle T => B (lived U g Φ) := fun B => by simpa using (held_const (G := AddCircle T) B).pushed held 0
  have pow : ∀ j : ℕ, ((mean fun i => thing (AddCircle T) (a i)) ^ j) (all (T := T) U Φ) = as fun g => (mean a ^ j) (lived U g Φ) := fun j => by
    rw [Anyhow.mean_thing, ← map_pow]; exact thing_as _ held
  refine ⟨(Anyhow.still_norm _ Φ).trans h.one, fun t => ⟨1, ?_⟩, fun v => ?_, fun s t v => ?_, h.runs, mean_le _ small', fun v => ?_, ?_, fun j hj t => ?_⟩
  · rw [one_smul]; exact Anyhow.go_still (lived U) _ Φ
  · show Anyhow.go (lived U) ((0 : ℝ) : AddCircle T) v = v
    rw [AddCircle.coe_zero]
    exact DFunLike.congr_fun (Anyhow.shift_zero (lived U)) v
  · show Anyhow.go (lived U) ((s + t : ℝ) : AddCircle T) v = _
    rw [AddCircle.coe_add]
    exact Anyhow.go_add (lived U) _ _ v
  · rw [Anyhow.mean_thing]; exact thing_calm h.calm v
  · rw [Anyhow.mean_thing, all, Anyhow.still, thing_as _ held]
    refine as_ge (hB _) fun g => ?_
    have := h.differ _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2
    rw [mean_sq]
    show 1 - D / 2 ≤ accord a (U (Anyhow.when g) Φ)
    rw [Scatter.agreement a _ (h.full _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2)]
    linarith
  · have e1 : (mean fun i => thing (AddCircle T) (a i)) (((mean fun i => thing (AddCircle T) (a i)) ^ j) (all (T := T) U Φ)) = as fun g => (mean a ^ (j + 1)) (lived U g Φ) := by
      rw [← pow, Foretold.pow_next]
    rw [e1, pow]
    show ‖(mean fun i => thing (AddCircle T) (a i)) (Anyhow.go (lived U) (t : AddCircle T) (as _)) - turn (ω * t) • Anyhow.go (lived U) (t : AddCircle T) (as _)‖ ≤ ε
    have h1 := Anyhow.shift_held (lived U) (t : AddCircle T) (hB (mean a ^ j))
    have h2 := Anyhow.shift_held (lived U) (t : AddCircle T) (hB (mean a ^ (j + 1)))
    have h3 : Held fun g : AddCircle T => turn (ω * t) • lived U g ((lived U (g - (t : AddCircle T))).symm ((mean a ^ (j + 1)) (lived U (g - (t : AddCircle T)) Φ))) := h2.smul _
    rw [Anyhow.go_as _ _ (hB _), Anyhow.go_as _ _ (hB _), Anyhow.mean_thing, thing_as _ h1, ← as_smul _ h2, ← as_sub (by simpa using (held_const (G := AddCircle T) (mean a)).pushed h1 0) h3]
    refine as_le hε fun g => ?_
    have f := h.foretold j hj (Anyhow.when (g - (t : AddCircle T))) (Anyhow.when g) (Anyhow.when_mem _).1 (Anyhow.when_mem _).2 (Anyhow.when_mem _).1 (Anyhow.when_mem _).2
    have w : turn (ω * (Anyhow.when g - Anyhow.when (g - (t : AddCircle T)))) = turn (ω * t) := Anyhow.wrap hm (by rw [AddCircle.coe_sub, Anyhow.when_coe, Anyhow.when_coe, sub_sub_cancel])
    rw [w, ← Foretold.pow_next] at f
    exact f

/-- **Time in our universe.** Suppose that quantum mechanics holds for the whole, and that `N` clocks are known to behave as in `Known` during a stretch of the history. Their readings scatter by `D`, and later readings can be foretold up to `ε`. Let `K` be any number of moments with `x < 1`, where `x = (K - 1) (ε + D / 2 + (K - 1) κ)`. Then there is a state `all U Φ` of a universe with the same clocks such that:

* The moments are made from the clocks. `Foretold.when` uses the average hand of the clocks, the movement and the state, and nothing else.
* Nothing changes in it: the movement does nothing to the state.
* Whatever is asked in it is answered by the average over the stretch. So a question whose answer does not depend on the outside time has the same answer as in our universe at every outside time.
* The state is exactly an equal sum of `K` moments that can be told apart perfectly.
* The movement takes each moment exactly to the next.
* The clocks show the moments. On average over the clocks and the moments, the mean square difference between a hand and the angle of the moment is at most `2 √((x + 2 K ε / (1 - x))² + 4 / K)`.
* Suppose that there is an outside time and that the common hand shows it up to `δ`. Then the moments are moments of the outside time: `clock` is the hand that shows the outside time itself, and in the moments it points at their angles, with a mean square difference of at most `(x + (δ + ε) / (1 - x))² + 4 / K`. -/
theorem ours [Nonempty ι] {K : ℕ} (hK : K ≠ 0) (h : Known U a Φ T ω κ D ε (K - 1)) (hκ : 0 ≤ κ) (hD : 0 ≤ D) (hε : 0 ≤ ε) (fits : Foretold.loss κ (D / 2) ε (K - 1) < 1) :
    ∃ moment : ℝ → World (AddCircle T) V,
      (∃ size : ‖mean fun i => thing (AddCircle T) (a i)‖ ≤ 1, moment = Foretold.when (move U) ω (mean fun i => thing (AddCircle T) (a i)) size (all U Φ) K) ∧
      (∀ t, move U t (all (T := T) U Φ) = all U Φ) ∧
      (∀ B : V →L[ℂ] V, ⟪all (T := T) U Φ, thing (AddCircle T) B (all U Φ)⟫_ℂ = overall fun g : AddCircle T => ⟪U (Anyhow.when g) Φ, B (U (Anyhow.when g) Φ)⟫_ℂ) ∧
      (∀ (B : V →L[ℂ] V) (c : ℂ), (∀ t, 0 ≤ t → t < T → ⟪U t Φ, B (U t Φ)⟫_ℂ = c) → ⟪all (T := T) U Φ, thing (AddCircle T) B (all U Φ)⟫_ℂ = c) ∧
      Orthonormal ℂ (fun k : Fin K => moment (2 * Real.pi * (k : ℕ) / K)) ∧
      all (T := T) U Φ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t θ, move U t (moment θ) = moment (θ + ω * t)) ∧
      (∑ k : Fin K, (∑ i, ‖thing (AddCircle T) (a i) (moment (2 * Real.pi * (k : ℕ) / K)) - turn (2 * Real.pi * (k : ℕ) / K) • moment (2 * Real.pi * (k : ℕ) / K)‖ ^ 2) / Fintype.card ι) / K ≤
        2 * √((Foretold.loss κ (D / 2) ε (K - 1) + 2 * K * ε / (1 - Foretold.loss κ (D / 2) ε (K - 1))) ^ 2 + 4 / K) ∧
      ∀ δ : ℝ, (∀ t, 0 ≤ t → t < T → ‖mean a (U t Φ) - turn (ω * t) • U t Φ‖ ≤ δ) →
        (∑ k : Fin K, ‖clock ω (moment (2 * Real.pi * (k : ℕ) / K)) - turn (2 * Real.pi * (k : ℕ) / K) • moment (2 * Real.pi * (k : ℕ) / K)‖ ^ 2) / K ≤ (Foretold.loss κ (D / 2) ε (K - 1) + (δ + ε) / (1 - Foretold.loss κ (D / 2) ε (K - 1))) ^ 2 + 4 / K := by
  have r := h.reliable hε
  have rest : ∀ t, move (T := T) U t (all U Φ) = all U Φ := fun t => Anyhow.go_still (lived U) _ Φ
  have ans : ∀ B : V →L[ℂ] V, ⟪all (T := T) U Φ, thing (AddCircle T) B (all U Φ)⟫_ℂ = overall fun g : AddCircle T => ⟪U (Anyhow.when g) Φ, B (U (Anyhow.when g) Φ)⟫_ℂ := fun B => Anyhow.shows B Φ
  obtain ⟨o, w, -⟩ := r.emerges hK hκ (by positivity) fits
  refine ⟨Foretold.when (move U) ω _ r.small (all U Φ) K, ⟨r.small, rfl⟩, rest, ans, fun B c hc => ?_, o, w, fun t θ => ?_, r.singles (fun i => (thing_norm (a i)).trans_le (h.small i)) hK hκ (by positivity) hε fits, fun δ hδ => ?_⟩
  · rw [ans]
    simp only [hc _ (Anyhow.when_mem _).1 (Anyhow.when_mem _).2, overall_const]
  · have := Instants.follows (U := (move (T := T) U t).toContinuousLinearMap) (p := 1) (turn_norm (ω * t)) (fun v => Imperfect.smooth_ticks r.zero r.add r.small t v) (by rw [one_smul]; exact rest t) K (turn θ)
    rw [one_smul] at this
    show move U t (Instants.instant _ _ K (turn θ)) = Instants.instant _ _ K (turn (θ + ω * t))
    rw [turn_add]
    exact this
  · refine r.joins hK hκ (by positivity) hε fits (clock_small ω) (fun v => Foretold.smooth_free r.small (fun s v => ?_) v) ?_
    · rw [Anyhow.mean_thing]
      exact clock_free U (held_const (mean a)) ω s v
    · have d0 := (norm_nonneg _).trans (hδ 0 le_rfl (Fact.out : 0 < T))
      have held := Anyhow.history_held (G := AddCircle T) (lived U) Φ
      have hB : Held fun g : AddCircle T => mean a (lived U g Φ) := by simpa using (held_const (G := AddCircle T) (mean a)).pushed held 0
      rw [Anyhow.mean_thing, all, Anyhow.still, clock_as ω held, thing_as _ held, ← as_sub (clock_held ω held) hB]
      refine as_le d0 fun g => ?_
      rw [norm_sub_rev]
      exact hδ _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2

/-- **Clocks that are different parts of the world.** Readings of two of them do not disturb each other. Then `κ = 1 / N` for `N` clocks. -/
theorem parts (small : ∀ i, ‖a i‖ ≤ 1) (separate : Separate a) (v : V) : ‖adjoint (mean a) v‖ ^ 2 ≤ ‖mean a v‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ‖v‖ ^ 2 := mean_calm a small separate v

#print axioms as_ge
#print axioms as_le
#print axioms as_sub
#print axioms push_calm
#print axioms thing_calm
#print axioms readings
#print axioms clock_bound
#print axioms clock_small
#print axioms clock_held
#print axioms clock_as
#print axioms seen_as
#print axioms clock_free
#print axioms Known.reliable
#print axioms ours
#print axioms parts
end Ourtime
