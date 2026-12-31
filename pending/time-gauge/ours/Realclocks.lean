import Ourtime
import Nochoice

/- **Time in any spacetime, without a law that takes states to states.** In a quantum theory of fields on a curved spacetime there is in general no operator that takes the state at one time to the state at another time. What there always is: one state `Φ` of the whole, which never changes, and for each thing and each time an operator. So here the hand of the clock `i` at the label `t` is an operator `a i t`. The labels say which readings of different clocks belong together, and nothing else is asked of them. Each clock can be anywhere in the spacetime, and nothing is said about what is between the clocks. -/
namespace Realclocks
open scoped InnerProductSpace ComplexConjugate
open Overall Histories Accord OneTime Ourtime ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- The common hand at the label `t`. -/
noncomputable def hand (a : ι → ℝ → V →L[ℂ] V) (t : ℝ) : V →L[ℂ] V := mean fun i => a i t

/-- **What is known.** The state `Φ` of the whole may be taken after everything that is known has been taken into account. The labels `t` run from `0` to `T`. In this stretch the hands go round a whole number of times, at the rate `ω`. At each label the common hand can nearly be exchanged with its opposite, up to `κ`. The clocks agree with each other up to `d`. And if the common hand has acted at the label `s`, up to `n` times, then what it does at the label `t` is what it does at `s`, turned on by `ω (t - s)`, up to `ε`. -/
structure Known [CompleteSpace V] (a : ι → ℝ → V →L[ℂ] V) (Φ : V) (T ω κ d ε : ℝ) (n : ℕ) : Prop where
  one : ‖Φ‖ = 1
  small : ∀ t, 0 ≤ t → t < T → ∀ i, ‖a i t‖ ≤ 1
  calm : ∀ t, 0 ≤ t → t < T → ∀ v, ‖adjoint (hand a t) v‖ ^ 2 ≤ ‖hand a t v‖ ^ 2 + κ * ‖v‖ ^ 2
  agree : ∀ t, 0 ≤ t → t < T → 1 - d ≤ ‖hand a t Φ‖ ^ 2
  foretold : ∀ j < n, ∀ s t, 0 ≤ s → s < T → 0 ≤ t → t < T → ‖hand a t ((hand a s ^ j) Φ) - turn (ω * (t - s)) • hand a s ((hand a s ^ j) Φ)‖ ≤ ε
  runs : ω ≠ 0
  round : ∃ m : ℤ, ω * T = 2 * Real.pi * m

variable {T ω κ d ε : ℝ} [Fact (0 < T)] {a : ι → ℝ → V →L[ℂ] V} {Φ : V}

/-- The movement in the universe without change. It only moves the labels on. -/
noncomputable def slide (t : ℝ) : World (AddCircle T) V →ₗᵢ[ℂ] World (AddCircle T) V := move (fun _ => LinearIsometryEquiv.refl ℂ V) t

/-- The state of the universe without change: the state `Φ` at every label. -/
noncomputable def same (Φ : V) : World (AddCircle T) V := as fun _ => Φ

/-- A thing with the operator `B t` at the label `t`, as one single thing without a label. -/
noncomputable def whole (B : ℝ → V →L[ℂ] V) : World (AddCircle T) V →L[ℂ] World (AddCircle T) V := push 0 fun g => B (Anyhow.when g)

theorem slide_as (t : ℝ) {f : AddCircle T → V} (hf : Held f) : slide t (as f) = as fun g => f (g - (t : AddCircle T)) := by
  show Anyhow.go _ (t : AddCircle T) (as f) = _
  rw [Anyhow.go_as _ _ hf]
  rfl

theorem bounded {B : ℝ → V →L[ℂ] V} {C : ℝ} (h : ∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ C) : Held fun g : AddCircle T => B (Anyhow.when g) := ⟨C, fun g => h _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2⟩

theorem whole_as {B : ℝ → V →L[ℂ] V} {C : ℝ} (h : ∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ C) {f : AddCircle T → V} (hf : Held f) : whole B (as f) = as fun g => B (Anyhow.when g) (f g) := by
  rw [whole, push_as (bounded h) hf]
  simp only [sub_zero]

theorem whole_small {B : ℝ → V →L[ℂ] V} {C : ℝ} (h : ∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ C) : ‖whole (T := T) B‖ ≤ C := push_small (fun g => h _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2) 0

omit [Fact (0 < T)] in
theorem hand_small (h : ∀ t, 0 ≤ t → t < T → ∀ i, ‖a i t‖ ≤ 1) (t : ℝ) (h0 : 0 ≤ t) (hT : t < T) : ‖hand a t‖ ≤ 1 := mean_le _ (h t h0 hT)

/-- The common hand of the universe without change. -/
theorem whole_mean (h : ∀ t, 0 ≤ t → t < T → ∀ i, ‖a i t‖ ≤ 1) : (mean fun i => whole (T := T) (a i)) = whole (hand a) := agree fun f hf => by
  have hi : ∀ i, Held fun g : AddCircle T => a i (Anyhow.when g) (f g) := fun i => by simpa using (bounded fun t h0 hT => h t h0 hT i).pushed hf 0
  have hs : Held fun g : AddCircle T => ∑ i, a i (Anyhow.when g) (f g) := by
    choose C hC using hi
    exact ⟨∑ i, C i, fun t => norm_sum_le_of_le _ fun i _ => hC i t⟩
  rw [whole_as (hand_small h) hf, mean_apply, Finset.sum_congr rfl fun i _ => whole_as (fun t h0 hT => h t h0 hT i) hf, ← as_sum _ hi, ← as_smul _ hs]
  simp only [hand, mean_apply]

variable [CompleteSpace V]

/-- The clocks do in the universe without change what `Foretold` asks of them. -/
theorem Known.reliable {n : ℕ} (h : Known a Φ T ω κ d ε n) (hε : 0 ≤ ε) : Foretold.Reliable (slide (T := T) (V := V)) (mean fun i => whole (T := T) (a i)) ω (same Φ) κ d ε n := by
  obtain ⟨m, hm⟩ := h.round
  have hs := hand_small h.small
  have held : Held fun _ : AddCircle T => Φ := ⟨‖Φ‖, fun _ => le_rfl⟩
  have hB : ∀ j : ℕ, Held fun g : AddCircle T => (hand a (Anyhow.when g) ^ j) Φ := fun j => ⟨‖Φ‖, fun g => Foretold.pow_small (fun v => by simpa using (hand a (Anyhow.when g)).le_of_opNorm_le (hs _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2) v) j Φ⟩
  have pow : ∀ j : ℕ, (whole (T := T) (hand a) ^ j) (same Φ) = as fun g => (hand a (Anyhow.when g) ^ j) Φ := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Foretold.pow_next, ih, whole_as hs (hB j)]
      simp only [Foretold.pow_next]
  rw [whole_mean h.small]
  refine ⟨(as_norm fun _ => rfl).trans h.one, fun t => ⟨1, ?_⟩, fun v => ?_, fun s t v => ?_, h.runs, whole_small hs, ?_, ?_, fun j hj t => ?_⟩
  · rw [one_smul, same, slide_as t held]
  · show Anyhow.go _ ((0 : ℝ) : AddCircle T) v = v
    rw [AddCircle.coe_zero]
    exact DFunLike.congr_fun (Anyhow.shift_zero _) v
  · show Anyhow.go _ ((s + t : ℝ) : AddCircle T) v = _
    rw [AddCircle.coe_add]
    exact Anyhow.go_add _ _ _ v
  · exact push_calm (bounded hs) fun g => h.calm _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2
  · rw [same, whole_as hs held]
    exact as_ge (by simpa using hB 1) fun g => h.agree _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2
  · have h1 : Held fun g : AddCircle T => (hand a (Anyhow.when (g - (t : AddCircle T))) ^ j) Φ := by obtain ⟨C, hC⟩ := hB j; exact ⟨C, fun g => hC _⟩
    have h2 : Held fun g : AddCircle T => (hand a (Anyhow.when (g - (t : AddCircle T))) ^ (j + 1)) Φ := by obtain ⟨C, hC⟩ := hB (j + 1); exact ⟨C, fun g => hC _⟩
    have h3 : Held fun g : AddCircle T => turn (ω * t) • (hand a (Anyhow.when (g - (t : AddCircle T))) ^ (j + 1)) Φ := h2.smul _
    rw [← Foretold.pow_next, pow, pow, slide_as t (hB j), slide_as t (hB (j + 1)), whole_as hs h1, ← as_smul _ h2, ← as_sub (by simpa using (bounded hs).pushed h1 0) h3]
    refine as_le hε fun g => ?_
    have f := h.foretold j hj (Anyhow.when (g - (t : AddCircle T))) (Anyhow.when g) (Anyhow.when_mem _).1 (Anyhow.when_mem _).2 (Anyhow.when_mem _).1 (Anyhow.when_mem _).2
    have w : turn (ω * (Anyhow.when g - Anyhow.when (g - (t : AddCircle T)))) = turn (ω * t) := Anyhow.wrap hm (by rw [AddCircle.coe_sub, Anyhow.when_coe, Anyhow.when_coe, sub_sub_cancel])
    rw [w, ← Foretold.pow_next] at f
    exact f

/-- **Good clocks.** Each clock shows the label with a mean square error of at most `δ²`. The clocks are read without disturbing each other or themselves, at the same label and at different ones. -/
structure Good (a : ι → ℝ → V →L[ℂ] V) (Φ : V) (T ω δ : ℝ) : Prop where
  one : ‖Φ‖ = 1
  small : ∀ t, 0 ≤ t → t < T → ∀ i, ‖a i t‖ ≤ 1
  reading : ∀ t, 0 ≤ t → t < T → ∀ i j, a i t * adjoint (a j t) = adjoint (a j t) * a i t
  quiet : ∀ s t, 0 ≤ s → s < T → 0 ≤ t → t < T → ∀ i j, a i s * a j t = a j t * a i s
  shows : ∀ t, 0 ≤ t → t < T → ∀ i, ‖a i t Φ - turn (ω * t) • Φ‖ ≤ δ
  runs : ω ≠ 0
  round : ∃ m : ℤ, ω * T = 2 * Real.pi * m

variable {δ : ℝ}

omit [Fact (0 < T)] in
theorem Good.common [Nonempty ι] (h : Good a Φ T ω δ) (t : ℝ) (h0 : 0 ≤ t) (hT : t < T) : ‖hand a t Φ - turn (ω * t) • Φ‖ ≤ δ := by
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have c : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have e : hand a t Φ - turn (ω * t) • Φ = (Fintype.card ι : ℂ)⁻¹ • ∑ i, (a i t Φ - turn (ω * t) • Φ) := by
    rw [hand, mean_apply, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ c, one_smul]
  rw [e, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ p]
  refine (norm_sum_le_of_le _ fun i _ => h.shows t h0 hT i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Fact (0 < T)] in
theorem Good.commute (h : Good a Φ T ω δ) {s t : ℝ} (s0 : 0 ≤ s) (sT : s < T) (t0 : 0 ≤ t) (tT : t < T) : hand a s * hand a t = hand a t * hand a s := by
  simp only [hand, mean, smul_mul_smul_comm, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => h.quiet s t s0 sT t0 tT i j

omit [Fact (0 < T)] in
/-- Good clocks do all that is asked for in `Known`. -/
theorem Good.known [Nonempty ι] (h : Good a Φ T ω δ) (n : ℕ) : Known a Φ T ω 0 (2 * δ) (2 * δ) n where
  one := h.one
  small := h.small
  calm t t0 tT v := readings (a := fun i => a i t) (h.reading t t0 tT) v
  agree t t0 tT := by
    have a1 := h.common t t0 tT
    have a2 := norm_sub_norm_le (turn (ω * t) • Φ) (hand a t Φ)
    rw [norm_smul, turn_norm, h.one, norm_sub_rev] at a2
    have a3 := (norm_nonneg _).trans a1
    rcases le_total 1 δ with q | q
    · nlinarith [sq_nonneg ‖hand a t Φ‖]
    · have : 1 - δ ≤ ‖hand a t Φ‖ := by linarith
      nlinarith
  foretold j _ s t s0 sT t0 tT := by
    have c : Commute (hand a t) (hand a s ^ j) := Commute.pow_right (h.commute t0 tT s0 sT) j
    have c' : Commute (hand a s) (hand a s ^ j) := Commute.pow_right (Commute.refl _) j
    have e : hand a t ((hand a s ^ j) Φ) - turn (ω * (t - s)) • hand a s ((hand a s ^ j) Φ) = (hand a s ^ j) (hand a t Φ - turn (ω * (t - s)) • hand a s Φ) := by
      rw [map_sub, map_smul, ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, c.eq, c'.eq]
    have f : hand a t Φ - turn (ω * (t - s)) • hand a s Φ = (hand a t Φ - turn (ω * t) • Φ) - turn (ω * (t - s)) • (hand a s Φ - turn (ω * s) • Φ) := by
      rw [smul_sub, smul_smul, ← turn_add, show ω * s + ω * (t - s) = ω * t by ring]
      abel
    rw [e]
    refine (Foretold.pow_small (fun v => by simpa using (hand a s).le_of_opNorm_le (hand_small h.small s s0 sT) v) j _).trans ?_
    rw [f]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, turn_norm, one_mul]
    linarith [h.common t t0 tT, h.common s s0 sT]
  runs := h.runs
  round := h.round

/-- **Time from good clocks.** There is one state `Φ` of the whole. It is not said that there is a law that takes states to states, nor what the spacetime is. There is at least one clock, and each clock shows the label `t`, which runs from `0` to `T`, with a mean square error of at most `δ²`. Let `K` be any number of moments with `x < 1`, where `x = 4 (K - 1) δ`. Then there is a state `same Φ` of a universe without labels, in which each clock is one single thing `whole (a i)`, such that:

* The moments are made from the clocks. `Foretold.when` uses the average hand of the clocks, the movement and the state, and nothing else. This matters, because with the label itself one could cut the state into pieces without any clock.
* Nothing changes in it: the movement does nothing to the state.
* Whatever is asked in it is answered by the average over the labels. So a question that has the same answer at all labels has this answer.
* The state is exactly an equal sum of `K` moments that can be told apart perfectly.
* The movement takes each moment exactly to the next.
* Every single clock shows the moments: on average over the moments the mean square difference between its hand and the angle of the moment is at most `(x + 4 δ / (1 - x))² + 4 / K`.
* And the moments are moments of the labels: `clock` shows the label itself, and in the moments it points at their angles, up to the same error. -/
theorem time [Nonempty ι] (h : Good a Φ T ω δ) {K : ℕ} (hK : K ≠ 0) (fits : 4 * (K - 1) * δ < 1) :
    ∃ moment : ℝ → World (AddCircle T) V,
      (∃ size : ‖mean fun i => whole (T := T) (a i)‖ ≤ 1, moment = Foretold.when slide ω (mean fun i => whole (a i)) size (same Φ) K) ∧
      (∀ t, slide t (same (T := T) Φ) = same Φ) ∧
      (∀ (B : ℝ → V →L[ℂ] V) (C : ℝ), (∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ C) → ⟪same (T := T) Φ, whole B (same Φ)⟫_ℂ = overall fun g : AddCircle T => ⟪Φ, B (Anyhow.when g) Φ⟫_ℂ) ∧
      (∀ (B : ℝ → V →L[ℂ] V) (C : ℝ), (∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ C) → ∀ c : ℂ, (∀ t, 0 ≤ t → t < T → ⟪Φ, B t Φ⟫_ℂ = c) → ⟪same (T := T) Φ, whole B (same Φ)⟫_ℂ = c) ∧
      Orthonormal ℂ (fun k : Fin K => moment (2 * Real.pi * (k : ℕ) / K)) ∧
      same (T := T) Φ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t θ, slide t (moment θ) = moment (θ + ω * t)) ∧
      (∀ i, (∑ k : Fin K, ‖whole (a i) (moment (2 * Real.pi * (k : ℕ) / K)) - turn (2 * Real.pi * (k : ℕ) / K) • moment (2 * Real.pi * (k : ℕ) / K)‖ ^ 2) / K ≤ (4 * (K - 1) * δ + 4 * δ / (1 - 4 * (K - 1) * δ)) ^ 2 + 4 / K) ∧
      (∑ k : Fin K, ‖clock ω (moment (2 * Real.pi * (k : ℕ) / K)) - turn (2 * Real.pi * (k : ℕ) / K) • moment (2 * Real.pi * (k : ℕ) / K)‖ ^ 2) / K ≤ (4 * (K - 1) * δ + 4 * δ / (1 - 4 * (K - 1) * δ)) ^ 2 + 4 / K := by
  have T0 : 0 < T := Fact.out
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans (h.shows 0 le_rfl T0 (Classical.arbitrary ι))
  have r := (h.known (K - 1)).reliable (T := T) (by positivity)
  have hs := hand_small h.small
  have held : Held fun _ : AddCircle T => Φ := ⟨‖Φ‖, fun _ => le_rfl⟩
  have k1 : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hK), Nat.cast_one]
  have x : Foretold.loss 0 (2 * δ) (2 * δ) (K - 1) = 4 * (K - 1) * δ := by rw [Foretold.loss, k1]; ring
  have fits' : Foretold.loss 0 (2 * δ) (2 * δ) (K - 1) < 1 := by rwa [x]
  have rest : ∀ t, slide t (same (T := T) Φ) = same Φ := fun t => slide_as t held
  have ans : ∀ (B : ℝ → V →L[ℂ] V) (C : ℝ), (∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ C) → ⟪same (T := T) Φ, whole B (same Φ)⟫_ℂ = overall fun g : AddCircle T => ⟪Φ, B (Anyhow.when g) Φ⟫_ℂ := fun B C hB => by
    have h1 : Held fun g : AddCircle T => B (Anyhow.when g) Φ := by simpa using (bounded hB).pushed held 0
    rw [same, whole_as hB held, as_inner held h1]
  obtain ⟨o, w, -⟩ := r.emerges hK le_rfl (by positivity) fits'
  have key : ∀ {X : World (AddCircle T) V →L[ℂ] World (AddCircle T) V}, ‖X‖ ≤ 1 → (∀ s v, X (slide (-s) (whole (hand a) (slide s v))) = slide (-s) (whole (hand a) (slide s (X v)))) → ‖X (same Φ) - whole (hand a) (same Φ)‖ ≤ 2 * δ →
      (∑ k : Fin K, ‖X (Foretold.when slide ω _ r.small (same Φ) K (2 * Real.pi * (k : ℕ) / K)) - turn (2 * Real.pi * (k : ℕ) / K) • Foretold.when slide ω _ r.small (same Φ) K (2 * Real.pi * (k : ℕ) / K)‖ ^ 2) / K ≤ (4 * (K - 1) * δ + 4 * δ / (1 - 4 * (K - 1) * δ)) ^ 2 + 4 / K := fun {X} hX free near => by
    have := r.joins hK le_rfl (by positivity) (by positivity) fits' hX (fun v => Foretold.smooth_free r.small (by rw [whole_mean h.small]; exact free) v) (δ := 2 * δ) (by rwa [whole_mean h.small])
    rwa [x, show 2 * δ + 2 * δ = 4 * δ by ring] at this
  refine ⟨Foretold.when slide ω _ r.small (same Φ) K, ⟨r.small, rfl⟩, rest, ans, fun B C hB c hc => ?_, o, w, fun t θ => ?_, fun i => ?_, ?_⟩
  · rw [ans B C hB]
    simp only [hc _ (Anyhow.when_mem _).1 (Anyhow.when_mem _).2, overall_const]
  · have := Instants.follows (U := (slide (T := T) (V := V) t).toContinuousLinearMap) (p := 1) (turn_norm (ω * t)) (fun v => Imperfect.smooth_ticks r.zero r.add r.small t v) (by rw [one_smul]; exact rest t) K (turn θ)
    rw [one_smul] at this
    show slide t (Instants.instant _ _ K (turn θ)) = Instants.instant _ _ K (turn (θ + ω * t))
    rw [turn_add]
    exact this
  · have hi : ∀ t, 0 ≤ t → t < T → ‖a i t‖ ≤ 1 := fun t t0 tT => h.small t t0 tT i
    refine key (whole_small hi) (fun s v => ?_) ?_
    · refine every (p := fun v => whole (a i) (slide (-s) (whole (hand a) (slide s v))) = slide (-s) (whole (hand a) (slide s (whole (a i) v)))) (isClosed_eq ?_ ?_) (fun f hf => ?_) v
      · exact (whole (a i)).continuous.comp ((slide (-s)).continuous.comp ((whole (hand a)).continuous.comp (slide s).continuous))
      · exact (slide (-s)).continuous.comp ((whole (hand a)).continuous.comp ((slide s).continuous.comp (whole (a i)).continuous))
      have h1 : Held fun g : AddCircle T => a i (Anyhow.when g) (f g) := by simpa using (bounded hi).pushed hf 0
      have h2 : Held fun g : AddCircle T => hand a (Anyhow.when (g + (s : AddCircle T))) (f g) := by
        obtain ⟨C, hC⟩ := hf
        exact ⟨C, fun g => (by simpa using (hand a _).le_of_opNorm_le (hs _ (Anyhow.when_mem _).1 (Anyhow.when_mem _).2) (f g) : _ ≤ ‖f g‖).trans (hC g)⟩
      have e : ∀ {f : AddCircle T → V}, Held f → slide (-s) (whole (hand a) (slide s (as f))) = as fun g => hand a (Anyhow.when (g + (s : AddCircle T))) (f g) := fun hf => seen_as _ (bounded hs) s hf
      beta_reduce
      rw [e hf, whole_as hi hf, e h1, whole_as hi h2]
      refine congrArg as (funext fun g => ?_)
      have c : a i (Anyhow.when g) * hand a (Anyhow.when (g + (s : AddCircle T))) = hand a (Anyhow.when (g + (s : AddCircle T))) * a i (Anyhow.when g) := by
        simp only [hand, mean, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun j _ => h.quiet _ _ (Anyhow.when_mem _).1 (Anyhow.when_mem _).2 (Anyhow.when_mem _).1 (Anyhow.when_mem _).2 i j
      exact DFunLike.congr_fun c (f g)
    · have h1 : Held fun g : AddCircle T => a i (Anyhow.when g) Φ := by simpa using (bounded hi).pushed held 0
      have h2 : Held fun g : AddCircle T => hand a (Anyhow.when g) Φ := by simpa using (bounded hs).pushed held 0
      rw [same, whole_as hi held, whole_as hs held, ← as_sub h1 h2]
      refine as_le (by positivity) fun g => ?_
      have q1 := h.shows _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2 i
      have q2 := h.common _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2
      calc _ = ‖(a i (Anyhow.when g) Φ - turn (ω * Anyhow.when g) • Φ) - (hand a (Anyhow.when g) Φ - turn (ω * Anyhow.when g) • Φ)‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  · refine key (clock_small ω) (fun s v => clock_free _ (bounded hs) ω s v) ?_
    have h2 : Held fun g : AddCircle T => hand a (Anyhow.when g) Φ := by simpa using (bounded hs).pushed held 0
    rw [same, clock_as ω held, whole_as hs held, ← as_sub (clock_held ω held) h2]
    refine as_le (by positivity) fun g => ?_
    have q2 := h.common _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2
    rw [norm_sub_rev]
    linarith

omit [Fintype ι] [Fact (0 < T)] in
/-- **If there is a law.** Let the state at the time `t` be `U t Φ`, for any `U`, and let the clock `i` have the same hand `b i` at all times. Then its hand at the label `t`, seen from the state `Φ`, is `b i` moved back by `U t`. If each clock shows the time up to `δ` and the readings do not disturb each other, the clocks are good. -/
theorem lawful {U : ℝ → V ≃ₗᵢ[ℂ] V} {b : ι → V →L[ℂ] V} (one : ‖Φ‖ = 1) (small : ∀ i, ‖b i‖ ≤ 1) (reading : ∀ i j, b i * adjoint (b j) = adjoint (b j) * b i)
    (quiet : ∀ s t, 0 ≤ s → s < T → 0 ≤ t → t < T → ∀ i j v, (U s).symm (b i (U s ((U t).symm (b j (U t v))))) = (U t).symm (b j (U t ((U s).symm (b i (U s v))))))
    (shows : ∀ t, 0 ≤ t → t < T → ∀ i, ‖b i (U t Φ) - turn (ω * t) • U t Φ‖ ≤ δ) (runs : ω ≠ 0) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) :
    Good (fun i t => ((U t).symm.toContinuousLinearEquiv : V →L[ℂ] V) ∘L b i ∘L ((U t).toContinuousLinearEquiv : V →L[ℂ] V)) Φ T ω δ where
  one := one
  small t _ _ i := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    show ‖(U t).symm (b i (U t v))‖ ≤ 1 * ‖v‖
    rw [LinearIsometryEquiv.norm_map]
    simpa using (b i).le_of_opNorm_le (small i) (U t v)
  reading t _ _ i j := by
    have adj : adjoint (((U t).symm.toContinuousLinearEquiv : V →L[ℂ] V) ∘L b j ∘L ((U t).toContinuousLinearEquiv : V →L[ℂ] V)) = ((U t).symm.toContinuousLinearEquiv : V →L[ℂ] V) ∘L adjoint (b j) ∘L ((U t).toContinuousLinearEquiv : V →L[ℂ] V) := by
      refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun x y => ?_) |>.symm
      show ⟪(U t).symm (adjoint (b j) (U t x)), y⟫_ℂ = ⟪x, (U t).symm (b j (U t y))⟫_ℂ
      rw [← (U t).inner_map_map, ← (U t).inner_map_map x, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, adjoint_inner_left]
    rw [adj]
    ext v
    show (U t).symm (b i (U t ((U t).symm (adjoint (b j) (U t v))))) = (U t).symm (adjoint (b j) (U t ((U t).symm (b i (U t v)))))
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    exact congrArg (U t).symm (DFunLike.congr_fun (reading i j) (U t v))
  quiet s t s0 sT t0 tT i j := ContinuousLinearMap.ext fun v => quiet s t s0 sT t0 tT i j v
  shows t t0 tT i := by
    show ‖(U t).symm (b i (U t Φ)) - turn (ω * t) • Φ‖ ≤ δ
    rw [← (U t).norm_map, map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply]
    exact shows t t0 tT i
  runs := runs
  round := round

#print axioms slide_as
#print axioms bounded
#print axioms whole_as
#print axioms whole_small
#print axioms hand_small
#print axioms whole_mean
#print axioms Known.reliable
#print axioms Good.common
#print axioms Good.commute
#print axioms Good.known
#print axioms time
#print axioms lawful
end Realclocks
