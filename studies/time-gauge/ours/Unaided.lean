import Nochoice
import Partless
import Corrections

/- **Time from comparisons alone.** `V` is the space of physical states of any theory: every state in it already obeys all constraints, and nothing in it changes. Only the comparisons `u i j` of the clocks are given, as on the page `Compared`, and one state `Φ`. No hands, no larger space, no energy and no outside time are given. This page builds all of them and proves that the result has `K` moments and a movement from each to the next. -/
namespace Unaided
open scoped InnerProductSpace ComplexConjugate
open Overall Histories Anyhow Nochoice Accord Instants OneTime ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]
variable {a : ι → V →L[ℂ] V} {Φ : V} {ω : ℝ} {K : ℕ}

/-- The hand of clock `i` in the built universe: the operator `a i` on the physical states, turned at the rate `ω`. -/
noncomputable def hand (ω : ℝ) (a : ι → V →L[ℂ] V) (i : ι) : World ℝ V →L[ℂ] World ℝ V := spun (fun t => turn (ω * t)) (a i)

/-- The state of the built universe: the physical state `Φ`, the same in every entry. -/
noncomputable def all (Φ : V) : World ℝ V := still (idle ℝ V) Φ

variable (V) in
/-- The movement of the built universe. -/
noncomputable def move (t : ℝ) : World ℝ V →ₗᵢ[ℂ] World ℝ V := (go (idle ℝ V) t).toLinearIsometry

theorem size (ω : ℝ) (t : ℝ) : ‖turn (ω * t)‖ = 1 := turn_norm _

theorem held_turned (ω : ℝ) (B : V →L[ℂ] V) {f : ℝ → V} (hf : Held f) : Held fun t => turn (ω * t) • B (f t) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨‖B‖ * C, fun t => by
    rw [norm_smul, turn_norm, one_mul]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _))⟩

theorem held_pow (ω : ℝ) (l : ℕ) (v : V) : Held fun t : ℝ => turn (ω * t) ^ l • v := ⟨‖v‖, fun t => by rw [norm_smul, norm_pow, turn_norm, one_pow, one_mul]⟩

theorem all_eq (Φ : V) : all Φ = as fun _ : ℝ => Φ := rfl

theorem pow_next (M : V →L[ℂ] V) (l : ℕ) (v : V) : (M ^ (l + 1)) v = M ((M ^ l) v) := by rw [pow_succ']; rfl

theorem pow_next' (M : World ℝ V →L[ℂ] World ℝ V) (l : ℕ) (v : World ℝ V) : (M ^ (l + 1)) v = M ((M ^ l) v) := by rw [pow_succ']; rfl

/-- The average hand of the built universe is the average of the `a i`, turned. -/
theorem mean_hand (ω : ℝ) (a : ι → V →L[ℂ] V) : mean (hand ω a) = spun (fun t => turn (ω * t)) (mean a) := by
  refine agree fun f hf => ?_
  have e : (fun t => turn (ω * t) • mean a (f t)) = fun t => (Fintype.card ι : ℂ)⁻¹ • ∑ i, turn (ω * t) • a i (f t) := funext fun t => by
    rw [mean_apply, smul_comm, Finset.smul_sum]
  have hs : Held fun t => ∑ i, turn (ω * t) • a i (f t) := by
    have := held_turned ω (∑ i, a i) hf
    simpa [Finset.smul_sum] using this
  rw [mean_apply, spun_as (size ω) _ hf, e, as_smul _ hs, as_sum Finset.univ fun i => held_turned ω (a i) hf]
  simp only [hand, spun_as (size ω) _ hf]

/-- What the average hand makes of the state in `l` steps. -/
theorem steps (ω : ℝ) (A : V →L[ℂ] V) (Φ : V) (l : ℕ) : (spun (fun t => turn (ω * t)) A ^ l) (all Φ) = as fun t => turn (ω * t) ^ l • (A ^ l) Φ := by
  induction l with
  | zero => simp [all_eq]
  | succ l ih =>
    rw [pow_next', ih, spun_as (size ω) _ (held_pow ω l _)]
    refine congrArg as (funext fun t => ?_)
    rw [map_smul, smul_smul, ← pow_succ', pow_next]

theorem steps_norm (ω : ℝ) (A : V →L[ℂ] V) (Φ : V) (l : ℕ) : ‖(spun (fun t => turn (ω * t)) A ^ l) (all Φ)‖ = ‖(A ^ l) Φ‖ := by
  rw [steps]
  exact as_norm fun t => by rw [norm_smul, norm_pow, turn_norm, one_pow, one_mul]

/-- **What comes out.** The built universe does not change under its movement; the movement turns every hand at the rate `ω`; the hands compare inside as the `a i` do in `Φ`; the state is an equal sum of `K` moments that can be told apart perfectly; the movement takes each moment to the next; and at the moment `θ` the average hand points at `θ` with a length of at least `s`. -/
structure Time (ω : ℝ) (a : ι → V →L[ℂ] V) (Φ : V) (K : ℕ) (s : ℝ) : Prop where
  rest : ∀ t, move V t (all Φ) = all Φ
  ticks : ∀ t i v, hand ω a i (move V t v) = turn (ω * t) • move V t (hand ω a i v)
  inside : ∀ i j, ⟪hand ω a i (all Φ), hand ω a j (all Φ)⟫_ℂ = ⟪a i Φ, a j Φ⟫_ℂ
  apart : Orthonormal ℂ fun k : Fin K => moment (hand ω a) (all Φ) K (2 * Real.pi * (k : ℕ) / K)
  sum : all Φ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (hand ω a) (all Φ) K (2 * Real.pi * (k : ℕ) / K)
  next : ∀ t θ, move V t (moment (hand ω a) (all Φ) K θ) = moment (hand ω a) (all Φ) K (θ + ω * t)
  points : ∃ s' : ℝ, s ≤ s' ∧ ∀ θ, ⟪moment (hand ω a) (all Φ) K θ, mean (hand ω a) (moment (hand ω a) (all Φ) K θ)⟫_ℂ = s' * turn θ

/-- **Moments from a condition on the state only.** Let `a i` be any operators on the physical states, and let the average of them, applied `K - 1` times to `Φ`, not give zero. Then the built universe has `K` moments. Nothing is asked about the order in which the `a i` act, and nothing about any state but `Φ`. The hand has the length `Instants.length (mean a) Φ K`. -/
theorem raised (one : ‖Φ‖ = 1) (runs : ω ≠ 0) (hK : K ≠ 0) (alive : ∀ n < K, 0 < ‖(mean a ^ n) Φ‖) : Time ω a Φ K (length (mean a) Φ K) := by
  have add : ∀ s t : ℝ, turn (ω * (s + t)) = turn (ω * s) * turn (ω * t) := turn_split ω
  have rest : ∀ t, move V t (all Φ) = all Φ := fun t => go_still _ t Φ
  have ticks : ∀ t (B : V →L[ℂ] V) v, spun (fun t => turn (ω * t)) B (move V t v) = turn (ω * t) • move V t (spun (fun t => turn (ω * t)) B v) := fun t B v => spun_turns (size ω) add B t v
  have one' : ‖all Φ‖ = 1 := (still_norm _ Φ).trans one
  have ht : Turns (mean (hand ω a)) (all Φ) := by
    rw [mean_hand]
    exact turning one' (fun t => ⟨1, by rw [one_smul]; exact rest t⟩) runs fun t v => ticks t _ v
  have al : ∀ n < K, 0 < ‖(mean (hand ω a) ^ n) (all Φ)‖ := fun n hn => by
    rw [mean_hand, steps_norm]
    exact alive n hn
  have len : length (mean (hand ω a)) (all Φ) K = length (mean a) Φ K := by
    simp only [length, mean_hand, steps_norm]
  refine ⟨rest, fun t i v => ticks t (a i) v, fun i j => ?_, ?_, ?_, fun t θ => ?_, _, le_rfl, fun θ => ?_⟩
  · rw [hand, hand, all_eq, spun_as (size ω) _ (still_held Φ), spun_as (size ω) _ (still_held Φ), as_inner (held_turned ω _ (still_held Φ)) (held_turned ω _ (still_held Φ))]
    have : (fun t : ℝ => ⟪turn (ω * t) • a i Φ, turn (ω * t) • a j Φ⟫_ℂ) = fun _ => ⟪a i Φ, a j Φ⟫_ℂ := funext fun t => by
      have k : conj (turn (ω * t)) * turn (ω * t) = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
      rw [inner_smul_left, inner_smul_right, ← mul_assoc, k, one_mul]
    rw [this]
    exact overall_const (G := ℝ) _
  · have := apart ht hK al
    simp only [mark_turn] at this
    exact this
  · have := whole (M := mean (hand ω a)) one' hK
    simp only [mark_turn] at this
    exact this
  · have := follows (M := mean (hand ω a)) (U := (move V t).toContinuousLinearMap) (p := 1) (turn_norm (ω * t)) (fun v => by rw [mean_hand]; exact ticks t _ v) (by rw [one_smul]; exact rest t) K (turn θ)
    rw [one_smul] at this
    rw [moment, moment, turn_add]
    exact this
  · rw [← len]
    exact points ht hK al (turn_norm θ)

theorem Time.weaken {s s' : ℝ} (h : Time ω a Φ K s') (le : s ≤ s') : Time ω a Φ K s := by
  obtain ⟨x, hx, p⟩ := h.points
  exact ⟨h.rest, h.ticks, h.inside, h.apart, h.sum, h.next, x, le.trans hx, p⟩

section steady
variable {M : V →L[ℂ] V} {δ : ℝ}

theorem pow_small (hM : ‖M‖ ≤ 1) (l : ℕ) (v : V) : ‖(M ^ l) v‖ ≤ ‖v‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_next]
    exact ((M.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hM)).trans ih

/-- If one step moves the state by at most `δ`, then `l` steps move it by at most `l δ`. -/
theorem drift (hM : ‖M‖ ≤ 1) (h : ‖M Φ - Φ‖ ≤ δ) (l : ℕ) : ‖(M ^ l) Φ - Φ‖ ≤ l * δ := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e : (M ^ (l + 1)) Φ - Φ = M ((M ^ l) Φ - Φ) + (M Φ - Φ) := by rw [pow_next, map_sub]; abel
    have m : ‖M ((M ^ l) Φ - Φ)‖ ≤ ‖(M ^ l) Φ - Φ‖ := (M.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hM)
    rw [e]
    push_cast
    linarith [norm_add_le (M ((M ^ l) Φ - Φ)) (M Φ - Φ)]

/-- If every `a j` leaves the state nearly as it is, so does their average. -/
theorem close [Nonempty ι] (small : ∀ i, ‖a i‖ ≤ 1) (one : ‖Φ‖ = 1) {g : ℝ} (near : ∀ j, g ≤ (⟪Φ, a j Φ⟫_ℂ).re) : ‖mean a Φ - Φ‖ ≤ √(2 * (1 - g)) := by
  have each : ∀ j, ‖a j Φ - Φ‖ ≤ √(2 * (1 - g)) := fun j => by
    refine Real.le_sqrt_of_sq_le ?_
    have e := @norm_sub_sq ℂ V _ _ _ (a j Φ) Φ
    have s : ‖a j Φ‖ ^ 2 ≤ 1 := by
      have := (a j).le_of_opNorm_le (small j) Φ
      rw [one, mul_one] at this
      exact pow_le_one₀ (norm_nonneg _) this
    have r : RCLike.re ⟪a j Φ, Φ⟫_ℂ = (⟪Φ, a j Φ⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    rw [e, r, one]
    linarith [near j]
  have n : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := ι)
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have e : mean a Φ - Φ = (Fintype.card ι : ℂ)⁻¹ • ∑ j, (a j Φ - Φ) := by
    rw [Finset.sum_sub_distrib, smul_sub, ← mean_apply, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ n, one_smul]
  rw [e, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ p]
  calc ‖∑ j, (a j Φ - Φ)‖ ≤ ∑ j, ‖a j Φ - Φ‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, √(2 * (1 - g)) := Finset.sum_le_sum fun j _ => each j
    _ = _ := by simp

/-- **Moments from operators that leave the state nearly as it is.** Let the average of the `a i` move `Φ` by at most `δ`, with `(K - 1) δ < 1`. Then the built universe has `K` moments, with a hand of length at least `(1 - 1 / K) (1 - (K - 1) δ)`. Nothing is asked about the order in which the `a i` act. -/
theorem steady (small : ∀ i, ‖a i‖ ≤ 1) (one : ‖Φ‖ = 1) (runs : ω ≠ 0) (hK : K ≠ 0) (h : ‖mean a Φ - Φ‖ ≤ δ) (fits : (K - 1) * δ < 1) :
    Time ω a Φ K ((1 - 1 / K) * (1 - (K - 1) * δ)) := by
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans h
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have k0 : (0 : ℝ) < K := by linarith
  have dn : ∀ n : ℕ, 1 - n * δ ≤ ‖(mean a ^ n) Φ‖ := fun n => by
    have := norm_sub_norm_le Φ ((mean a ^ n) Φ)
    rw [norm_sub_rev, one] at this
    linarith [drift (mean_le a small) h n]
  have up : ∀ n : ℕ, n < K → (n : ℝ) * δ ≤ (K - 1) * δ := fun n hn => by
    have : (n : ℝ) + 1 ≤ K := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right (by linarith) δ0
  have alive : ∀ n < K, 0 < ‖(mean a ^ n) Φ‖ := fun n hn => by linarith [dn n, up n hn]
  refine (raised one runs hK alive).weaken ?_
  have term : ∀ l ∈ Finset.range (K - 1), 1 - (K - 1) * δ ≤ ‖(mean a ^ (l + 1)) Φ‖ / ‖(mean a ^ l) Φ‖ := fun l hl => by
    have hl' : l + 1 < K := by have := Finset.mem_range.mp hl; omega
    rw [le_div_iff₀ (alive l (by omega))]
    have d1 : ‖(mean a ^ l) Φ‖ ≤ 1 := (pow_small (mean_le a small) l Φ).trans one.le
    nlinarith [dn (l + 1), up (l + 1) hl', alive l (by omega)]
  have s := Finset.card_nsmul_le_sum (Finset.range (K - 1)) _ _ term
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_pred (Nat.pos_of_ne_zero hK)] at s
  rw [length]
  calc (1 - 1 / (K : ℝ)) * (1 - (K - 1) * δ) = (K : ℝ)⁻¹ * (((K : ℝ) - 1) * (1 - (K - 1) * δ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left s (by positivity)
end steady

section comparisons
open Compared Corrections Partless
variable {u : ι → ι → V →L[ℂ] V}

theorem small_of (h : Sound u) (i j : ι) : ‖u i j‖ ≤ 1 := by
  classical
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by rw [one_mul]; exact h.small i j w

/-- The hands `φ j • u r j` compare in `Φ` as the comparisons do, up to what the comparison with `r` loses. -/
theorem compares (h : Sound u) (one : ‖Φ‖ = 1) (r : ι) (φ : ι → ℂ) (hφ : ∀ j, ‖φ j‖ = 1) (i j : ι) :
    ‖⟪(φ i • u r i) Φ, (φ j • u r j) Φ⟫_ℂ - conj (φ i) * φ j * ⟪Φ, u i j Φ⟫_ℂ‖ ≤ √(1 - ‖u r j Φ‖ ^ 2) := by
  classical
  have p := h.price_inner r j i Φ Φ
  rw [one, one_pow, one_mul] at p
  have q : ‖⟪Φ, u i j Φ - u i r (u r j Φ)⟫_ℂ‖ ≤ √(1 - ‖u r j Φ‖ ^ 2) := Real.le_sqrt_of_sq_le p
  have e : ⟪(φ i • u r i) Φ, (φ j • u r j) Φ⟫_ℂ - conj (φ i) * φ j * ⟪Φ, u i j Φ⟫_ℂ = -(conj (φ i) * φ j * ⟪Φ, u i j Φ - u i r (u r j Φ)⟫_ℂ) := by
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right, h.back r i, inner_sub_right]
    ring
  rw [e, norm_neg, norm_mul, norm_mul, RCLike.norm_conj, hφ, hφ, one_mul, one_mul]
  exact q

/-- **Time from comparisons alone, with a condition on the state only.**

*Put in:* the comparisons `u i j` of the clocks on the physical states, that they are sound (no negative squared length), one physical state `Φ` of length one, a reference clock `r`, and a zero point `φ j` for each clock. In `Φ` every clock agrees with `r` with strength at least `g`: the real part of `φ j ⟪Φ, u r j Φ⟫` is at least `g`. And `(K - 1) √(2 (1 - g)) < 1`. Nothing is asked about loops, about the order in which comparisons act, or about any other state.

*Comes out:* a universe that does not change, with a movement and with hands that the movement turns at the rate `ω`; it is an equal sum of `K` moments that can be told apart perfectly; the movement takes each moment to the next; the average hand points at the moment with a length of at least `(1 - 1 / K) (1 - (K - 1) √(2 (1 - g)))`; and the hands compare inside as the given comparisons do in `Φ`, up to the zero points and up to what the comparison with `r` loses. -/
theorem time (h : Sound u) (one : ‖Φ‖ = 1) (r : ι) (φ : ι → ℂ) (hφ : ∀ j, ‖φ j‖ = 1) {g : ℝ} (near : ∀ j, g ≤ (φ j * ⟪Φ, u r j Φ⟫_ℂ).re) (runs : ω ≠ 0) (hK : K ≠ 0)
    (fits : (K - 1) * √(2 * (1 - g)) < 1) :
    Time ω (fun j => φ j • u r j) Φ K ((1 - 1 / K) * (1 - (K - 1) * √(2 * (1 - g)))) ∧
      ∀ i j, ‖⟪hand ω (fun j => φ j • u r j) i (all Φ), hand ω (fun j => φ j • u r j) j (all Φ)⟫_ℂ - conj (φ i) * φ j * ⟪Φ, u i j Φ⟫_ℂ‖ ≤ √(1 - ‖u r j Φ‖ ^ 2) := by
  haveI : Nonempty ι := ⟨r⟩
  have small : ∀ j, ‖φ j • u r j‖ ≤ 1 := fun j => by
    rw [norm_smul, hφ, one_mul]
    exact small_of h r j
  have c := close (a := fun j => φ j • u r j) small one (g := g) fun j => by
    rw [ContinuousLinearMap.smul_apply, inner_smul_right]
    exact near j
  have T := steady (ω := ω) small one runs hK c fits
  exact ⟨T, fun i j => by rw [T.inside]; exact compares h one r φ hφ i j⟩

/-- **Time from comparisons alone, for comparisons that nearly commute.**

*Put in:* sound comparisons `u i j`, one physical state `Φ` of length one, a reference clock `r`. The pairs agree in `Φ`, on average, with more than `(K - 1) (1 / N + stir)` plus the average of what the comparisons with `r` lose in `Φ`. Here `stir` says how much the order matters in which a comparison with `r` and the reverse of another one act.

*Comes out:* the same as in `time`, with a hand of length at least `(1 - 1 / K) √(agreement - loss - (K - 1) (1 / N + stir))`. -/
theorem time_stir [CompleteSpace V] [DecidableEq ι] (h : Sound u) (one : ‖Φ‖ = 1) (r : ι) (runs : ω ≠ 0) (hK : K ≠ 0)
    (hc : (K - 1) * ((Fintype.card ι : ℝ)⁻¹ + stir fun j => u r j) + (Fintype.card ι : ℝ)⁻¹ * ∑ j, √(1 - ‖u r j Φ‖ ^ 2) < agreement u Φ) :
    Time ω (fun j => u r j) Φ K ((1 - 1 / K) * √(agreement u Φ - (Fintype.card ι : ℝ)⁻¹ * ∑ j, √(1 - ‖u r j Φ‖ ^ 2) - (K - 1) * ((Fintype.card ι : ℝ)⁻¹ + stir fun j => u r j))) ∧
      ∀ i j, ‖⟪hand ω (fun j => u r j) i (all Φ), hand ω (fun j => u r j) j (all Φ)⟫_ℂ - ⟪Φ, u i j Φ⟫_ℂ‖ ≤ √(1 - ‖u r j Φ‖ ^ 2) := by
  have small : ∀ j, ‖u r j‖ ≤ 1 := small_of h r
  have κ0 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ + stir fun j => u r j := add_nonneg (by positivity) (stir_nonneg _)
  have ref := (abs_le.mp (reference h one r)).1
  have acc : agreement u Φ - (Fintype.card ι : ℝ)⁻¹ * ∑ j, √(1 - ‖u r j Φ‖ ^ 2) ≤ ‖mean (fun j => u r j) Φ‖ ^ 2 := by rw [mean_sq]; linarith
  have hc' : (K - 1 : ℝ) * ((Fintype.card ι : ℝ)⁻¹ + stir fun j => u r j) < ‖mean (fun j => u r j) Φ‖ ^ 2 := by linarith
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have L := long one κ0 (stir_calm small) hK hc'
  have le : (1 - 1 / (K : ℝ)) * √(agreement u Φ - (Fintype.card ι : ℝ)⁻¹ * ∑ j, √(1 - ‖u r j Φ‖ ^ 2) - (K - 1) * ((Fintype.card ι : ℝ)⁻¹ + stir fun j => u r j)) ≤ length (mean fun j => u r j) Φ K :=
    le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by rw [sub_nonneg, div_le_one (by linarith)]; exact k1)) L
  have T := (raised (ω := ω) one runs hK fun n hn => lives one κ0 (stir_calm small) hc' hn).weaken le
  refine ⟨T, fun i j => ?_⟩
  rw [T.inside]
  have := compares h one r (fun _ => 1) (fun _ => by simp) i j
  simpa using this
end comparisons

#print axioms size
#print axioms held_turned
#print axioms held_pow
#print axioms all_eq
#print axioms pow_next
#print axioms pow_next'
#print axioms mean_hand
#print axioms steps
#print axioms steps_norm
#print axioms raised
#print axioms Time.weaken
#print axioms pow_small
#print axioms drift
#print axioms close
#print axioms steady
#print axioms small_of
#print axioms compares
#print axioms time
#print axioms time_stir
end Unaided
