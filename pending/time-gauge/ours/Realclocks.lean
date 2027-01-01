import Ourtime
import Peaked

/- **Time in any spacetime, without a law that takes states to states.** In a quantum theory of fields on a curved spacetime there is in general no operator that takes the state at one time to the state at another time. What there always is: one state `Φ` of the whole, which never changes, and for each thing and each time an operator. So here the hand of the clock `i` at the label `t` is an operator `a i t`. The labels say which readings of different clocks belong together, and nothing else is asked of them. Each clock can be anywhere in the spacetime, and nothing is said about what is between the clocks. -/
namespace Realclocks
open scoped InnerProductSpace ComplexConjugate
open Overall Histories Accord OneTime Ourtime Instants Imperfect ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- The common hand at the label `t`. -/
noncomputable def hand (a : ι → ℝ → V →L[ℂ] V) (t : ℝ) : V →L[ℂ] V := mean fun i => a i t

variable {T ω δ : ℝ} [Fact (0 < T)] {a : ι → ℝ → V →L[ℂ] V} {Φ : V}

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

/-- **Good clocks.** There is at least the state `Φ` of the whole, which never changes, and for each clock `i` and each label `t` between `0` and `T` an operator `a i t`, the hand. All that is asked is that each clock shows the label, with a mean square error of at most `δ²`. In the stretch from `0` to `T` the hands go round a whole number of times, at the rate `ω`. -/
structure Good (a : ι → ℝ → V →L[ℂ] V) (Φ : V) (T ω δ : ℝ) : Prop where
  one : ‖Φ‖ = 1
  small : ∀ t, 0 ≤ t → t < T → ∀ i, ‖a i t‖ ≤ 1
  shows : ∀ t, 0 ≤ t → t < T → ∀ i, ‖a i t Φ - turn (ω * t) • Φ‖ ≤ δ
  runs : ω ≠ 0
  round : ∃ m : ℤ, ω * T = 2 * Real.pi * m

omit [Fact (0 < T)] in
/-- The average hand shows the label at least as well as the clocks do. -/
theorem Good.common [Nonempty ι] (h : Good a Φ T ω δ) (t : ℝ) (h0 : 0 ≤ t) (hT : t < T) : ‖hand a t Φ - turn (ω * t) • Φ‖ ≤ δ := by
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have c : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have e : hand a t Φ - turn (ω * t) • Φ = (Fintype.card ι : ℂ)⁻¹ • ∑ i, (a i t Φ - turn (ω * t) • Φ) := by
    rw [hand, mean_apply, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ c, one_smul]
  rw [e, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ p]
  refine (norm_sum_le_of_le _ fun i _ => h.shows t h0 hT i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Fintype ι] in
theorem Good.pos [Nonempty ι] (h : Good a Φ T ω δ) : 0 ≤ δ := (norm_nonneg _).trans (h.shows 0 le_rfl Fact.out (Classical.arbitrary ι))

/-! ### The label as a hand -/

/-- What the label shows after a shift. -/
theorem shifted (hm : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (g : AddCircle T) (s : ℝ) : turn (ω * Anyhow.when (g + (s : AddCircle T))) = turn (ω * Anyhow.when g) * turn (ω * s) := by
  obtain ⟨m, hm⟩ := hm
  rw [Anyhow.wrap hm (x := Anyhow.when (g + (s : AddCircle T))) (y := Anyhow.when g + s) (by rw [AddCircle.coe_add, Anyhow.when_coe, Anyhow.when_coe]), mul_add, turn_add, mul_comm]

/-- The state after `l` steps of the label. -/
noncomputable def step (ω : ℝ) (Φ : V) (l : ℕ) : World (AddCircle T) V := as fun g => turn (ω * Anyhow.when g) ^ l • Φ

theorem step_held (ω : ℝ) (Φ : V) (l : ℕ) : Held fun g : AddCircle T => turn (ω * Anyhow.when g) ^ l • Φ := ⟨‖Φ‖, fun g => by rw [norm_smul, norm_pow, turn_norm, one_pow, one_mul]⟩

theorem step_norm (ω : ℝ) (l : ℕ) : ‖step (T := T) ω Φ l‖ = ‖Φ‖ := as_norm fun g => by rw [norm_smul, norm_pow, turn_norm, one_pow, one_mul]

theorem step_zero (ω : ℝ) : step (T := T) ω Φ 0 = same Φ := by simp [step, same]

theorem step_slide (hm : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (t : ℝ) (l : ℕ) : slide t (step (T := T) ω Φ l) = turn (ω * -t) ^ l • step ω Φ l := by
  rw [step, slide_as t (step_held ω Φ l), ← as_smul _ (step_held ω Φ l)]
  refine congrArg as (funext fun g => ?_)
  rw [show g - (t : AddCircle T) = g + ((-t : ℝ) : AddCircle T) by rw [AddCircle.coe_neg, sub_eq_add_neg], shifted hm, mul_pow, smul_smul, mul_comm]

theorem clock_step (ω : ℝ) (l : ℕ) : clock ω (step (T := T) ω Φ l) = step ω Φ (l + 1) := by
  rw [step, clock_as ω (step_held ω Φ l), step]
  simp only [smul_smul, pow_succ']

/-- Things that go with different numbers of steps have nothing in common. -/
theorem parted (runs : ω ≠ 0) {x y : World (AddCircle T) V} {l j : ℕ} (ne : l ≠ j) (hx : ∀ t, slide t x = turn (ω * -t) ^ l • x) (hy : ∀ t, slide t y = turn (ω * -t) ^ j • y) : ⟪x, y⟫_ℂ = 0 := by
  have d : (l : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  set t : ℝ := Real.pi / (ω * (l - j)) with ht
  have i := (slide (T := T) (V := V) t).inner_map_map x y
  have c : ∀ n : ℕ, turn (ω * -t) ^ n = turn (n * (ω * -t)) := fun n => by
    rw [turn, turn, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have m : conj (turn (l * (ω * -t))) * turn (j * (ω * -t)) = -1 := by
    have : conj (turn (l * (ω * -t))) = turn (-(l * (ω * -t))) := by
      rw [turn, turn, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [this, ← turn_add, show j * (ω * -t) + -(l * (ω * -t)) = Real.pi by rw [ht]; field_simp; ring, turn, Complex.exp_pi_mul_I]
  rw [hx, hy, inner_smul_left, inner_smul_right, c, c, ← mul_assoc, m, neg_one_mul] at i
  have : (2 : ℂ) * ⟪x, y⟫_ℂ = 0 := by linear_combination -i
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- The length of a sum of things without anything in common. -/
theorem lengths {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ℕ → E} (apart : ∀ l j, l ≠ j → ⟪v l, v j⟫_ℂ = 0) (K : ℕ) : ‖∑ l ∈ Finset.range K, v l‖ ^ 2 = ∑ l ∈ Finset.range K, ‖v l‖ ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have z : ⟪∑ l ∈ Finset.range K, v l, v K⟫_ℂ = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun l hl => apart l K (Finset.mem_range.mp hl).ne
    rw [Finset.sum_range_succ, Finset.sum_range_succ, @norm_add_sq ℂ, z, ih]
    simp

/-- The moment `z` of the label. No clock is in it. -/
noncomputable def ideal (ω : ℝ) (Φ : V) (K : ℕ) (z : ℂ) : World (AddCircle T) V := (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj z ^ l • step ω Φ l

theorem ideal_as (ω : ℝ) (K : ℕ) (z : ℂ) : ideal (T := T) ω Φ K z = as fun g => Peaked.kernel K (conj z * turn (ω * Anyhow.when g)) • Φ := by
  have e : ∀ l : ℕ, conj z ^ l • step (T := T) ω Φ l = as fun g => conj z ^ l • turn (ω * Anyhow.when g) ^ l • Φ := fun l => (as_smul _ (step_held ω Φ l)).symm
  have hl : ∀ l : ℕ, Held fun g : AddCircle T => conj z ^ l • turn (ω * Anyhow.when g) ^ l • Φ := fun l => (step_held ω Φ l).smul _
  have hs : Held fun g : AddCircle T => ∑ l ∈ Finset.range K, conj z ^ l • turn (ω * Anyhow.when g) ^ l • Φ := by
    choose C hC using hl
    exact ⟨∑ l ∈ Finset.range K, C l, fun g => norm_sum_le_of_le _ fun l _ => hC l g⟩
  rw [ideal, Finset.sum_congr rfl fun l _ => e l, ← as_sum _ hl, ← as_smul _ hs]
  refine congrArg as (funext fun g => ?_)
  simp only [Peaked.kernel, mul_smul, Finset.sum_smul, mul_pow]

variable {K : ℕ} {z : ℂ}

theorem ideal_held (ω : ℝ) (Φ : V) (K : ℕ) (hz : ‖z‖ = 1) : Held fun g : AddCircle T => Peaked.kernel K (conj z * turn (ω * Anyhow.when g)) • Φ := ⟨(√K)⁻¹ * K * ‖Φ‖, fun g => by
  rw [norm_smul]
  gcongr
  exact Peaked.kernel_le K (by rw [norm_mul, RCLike.norm_conj, hz, turn_norm, one_mul])⟩

omit [Fact (0 < T)] in
theorem sum_norm (hz : ‖z‖ = 1) (hK : K ≠ 0) {v : ℕ → World (AddCircle T) V} (apart : ∀ l j, l ≠ j → ⟪v l, v j⟫_ℂ = 0) {r : ℝ} (r0 : 0 ≤ r) (h : ∀ l < K, ‖v l‖ ≤ r) : ‖(((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj z ^ l • v l‖ ≤ r := by
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have s := lengths (v := fun l => conj z ^ l • v l) (fun l j ne => by rw [inner_smul_left, inner_smul_right, apart l j ne, mul_zero, mul_zero]) K
  have b : ‖∑ l ∈ Finset.range K, conj z ^ l • v l‖ ^ 2 ≤ K * r ^ 2 := by
    rw [s]
    refine (Finset.sum_le_sum fun l hl => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    rw [norm_smul, norm_pow, RCLike.norm_conj, hz, one_pow, one_mul]
    have := h l (Finset.mem_range.mp hl)
    gcongr
  refine abs_le_of_sq_le_sq' ?_ r0 |>.2
  rw [norm_smul, mul_pow, Complex.norm_real, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt k0.le, inv_mul_le_iff₀ k0]
  exact b

theorem ideal_norm (one : ‖Φ‖ = 1) (runs : ω ≠ 0) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) (hz : ‖z‖ = 1) (hK : K ≠ 0) : ‖ideal (T := T) ω Φ K z‖ = 1 := by
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have s := lengths (v := fun l => conj z ^ l • step (T := T) ω Φ l) (fun l j ne => by rw [inner_smul_left, inner_smul_right, parted runs ne (fun t => step_slide round t l) fun t => step_slide round t j, mul_zero, mul_zero]) K
  have e : ∑ l ∈ Finset.range K, ‖conj z ^ l • step (T := T) ω Φ l‖ ^ 2 = K := by
    simp only [norm_smul, norm_pow, RCLike.norm_conj, hz, one_pow, step_norm, one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [e] at s
  have : ‖ideal (T := T) ω Φ K z‖ ^ 2 = 1 := by
    rw [ideal, norm_smul, mul_pow, s, Complex.norm_real, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt k0.le, inv_mul_cancel₀ k0.ne']
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

/-! ### The moments that the clocks make -/

theorem Good.size (h : Good a Φ T ω δ) : ‖mean fun i => whole (T := T) (a i)‖ ≤ 1 := by
  rw [whole_mean h.small]
  exact whole_small (hand_small h.small)

/-- The even part of the average hand of the clocks. -/
noncomputable def Good.beat (h : Good a Φ T ω δ) : World (AddCircle T) V →L[ℂ] World (AddCircle T) V := smooth slide ω (mean fun i => whole (T := T) (a i)) h.size

/-- **The moment `θ`.** It is made from the hands of the clocks, the movement and the state, and from nothing else. This matters: with the label itself one could cut the state into pieces without any clock. -/
noncomputable def Good.moment (h : Good a Φ T ω δ) (K : ℕ) (θ : ℝ) : World (AddCircle T) V := instant h.beat (same Φ) K (turn θ)

theorem slide_zero (v : World (AddCircle T) V) : slide 0 v = v := by
  show Anyhow.go _ ((0 : ℝ) : AddCircle T) v = v
  rw [AddCircle.coe_zero]
  exact DFunLike.congr_fun (Anyhow.shift_zero _) v

theorem slide_add (s t : ℝ) (v : World (AddCircle T) V) : slide (s + t) v = slide s (slide t v) := by
  show Anyhow.go _ ((s + t : ℝ) : AddCircle T) v = _
  rw [AddCircle.coe_add]
  exact Anyhow.go_add _ _ _ v

theorem Good.ticks (h : Good a Φ T ω δ) (t : ℝ) (v : World (AddCircle T) V) : h.beat (slide t v) = turn (ω * t) • slide t (h.beat v) := smooth_ticks slide_zero slide_add h.size t v

theorem Good.follow [Nonempty ι] (h : Good a Φ T ω δ) (l : ℕ) : ‖h.beat (step ω Φ l) - step ω Φ (l + 1)‖ ≤ δ := by
  rw [← clock_step]
  refine even_near (seen_le h.size) (clock ω) fun s => ?_
  have hs := hand_small h.small
  have e : slide (-s) (whole (hand a) (slide s (step (T := T) ω Φ l))) = as fun g => hand a (Anyhow.when (g + (s : AddCircle T))) (turn (ω * Anyhow.when g) ^ l • Φ) := seen_as _ (bounded hs) s (step_held ω Φ l)
  have h1 : Held fun g : AddCircle T => hand a (Anyhow.when (g + (s : AddCircle T))) (turn (ω * Anyhow.when g) ^ l • Φ) := ⟨1 * ‖Φ‖, fun g => by
    refine (hand a _).le_of_opNorm_le_of_le (hs _ (Anyhow.when_mem _).1 (Anyhow.when_mem _).2) ?_
    rw [norm_smul, norm_pow, turn_norm, one_pow, one_mul]⟩
  have h2 : Held fun g : AddCircle T => conj (turn (ω * s)) • hand a (Anyhow.when (g + (s : AddCircle T))) (turn (ω * Anyhow.when g) ^ l • Φ) := h1.smul _
  rw [seen_apply, whole_mean h.small, e, clock_step, step, ← as_smul _ h1, ← as_sub h2 (step_held ω Φ (l + 1))]
  refine as_le h.pos fun g => ?_
  have q := h.common _ (Anyhow.when_mem (g + (s : AddCircle T))).1 (Anyhow.when_mem (g + (s : AddCircle T))).2
  have f : conj (turn (ω * s)) • hand a (Anyhow.when (g + (s : AddCircle T))) (turn (ω * Anyhow.when g) ^ l • Φ) - turn (ω * Anyhow.when g) ^ (l + 1) • Φ = (conj (turn (ω * s)) * turn (ω * Anyhow.when g) ^ l) • (hand a (Anyhow.when (g + (s : AddCircle T))) Φ - turn (ω * Anyhow.when (g + (s : AddCircle T))) • Φ) := by
    have u : conj (turn (ω * s)) * turn (ω * s) = 1 := conj_turn _
    rw [map_smul, smul_smul, smul_sub, smul_smul, shifted h.round]
    congr 2
    linear_combination (-(turn (ω * Anyhow.when g) ^ (l + 1))) * u
  rw [f, norm_smul, norm_mul, RCLike.norm_conj, norm_pow, turn_norm, turn_norm, one_pow, one_mul, one_mul]
  exact q

/-- After `l` steps the clocks are at most `l δ` away from the label. -/
theorem Good.near [Nonempty ι] (h : Good a Φ T ω δ) (l : ℕ) : ‖(h.beat ^ l) (same Φ) - step ω Φ l‖ ≤ l * δ := by
  induction l with
  | zero => simp [step_zero]
  | succ l ih =>
    have e : (h.beat ^ (l + 1)) (same Φ) - step ω Φ (l + 1) = h.beat ((h.beat ^ l) (same Φ) - step ω Φ l) + (h.beat (step ω Φ l) - step ω Φ (l + 1)) := by
      rw [Foretold.pow_next, map_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have b : ‖h.beat ((h.beat ^ l) (same Φ) - step ω Φ l)‖ ≤ ‖(h.beat ^ l) (same Φ) - step ω Φ l‖ := Foretold.smooth_small h.size _
    push_cast
    linarith [h.follow l]

theorem Good.slides (h : Good a Φ T ω δ) (t : ℝ) (l : ℕ) : slide t ((h.beat ^ l) (same Φ)) = turn (ω * -t) ^ l • (h.beat ^ l) (same Φ) := by
  induction l with
  | zero =>
    have := step_slide (T := T) (Φ := Φ) h.round t 0
    simpa [step_zero] using this
  | succ l ih =>
    have u : turn (ω * -t) * turn (ω * t) = 1 := by rw [← turn_add, show ω * t + ω * -t = 0 by ring]; simp [turn]
    have e : ∀ v, slide t (h.beat v) = turn (ω * -t) • h.beat (slide t v) := fun v => by rw [h.ticks, smul_smul, u, one_smul]
    rw [Foretold.pow_next, e, ih, map_smul, smul_smul, pow_succ']

theorem Good.turns (h : Good a Φ T ω δ) : Turns h.beat (same Φ) := fun l k ne => parted h.runs ne (fun t => h.slides t l) fun t => h.slides t k

omit [Fintype ι] in
theorem Good.within [Nonempty ι] (h : Good a Φ T ω δ) {l : ℕ} (hl : l < K) : l * δ ≤ (K - 1) * δ := by
  have : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have := h.pos
  gcongr
  linarith

section fits
variable [Nonempty ι] (h : Good a Φ T ω δ) (hK : K ≠ 0) (fits : (K - 1) * δ < 1)
include h hK

theorem Good.close (θ : ℝ) : ‖h.moment K θ - ideal ω Φ K (turn θ)‖ ≤ 2 * ((K - 1) * δ) := by
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have δ0 := h.pos
  have e : h.moment K θ - ideal ω Φ K (turn θ) = (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj (turn θ) ^ l • (rung h.beat (same Φ) l - step ω Φ l) := by
    simp only [Good.moment, instant, ideal, smul_sub, Finset.sum_sub_distrib]
  rw [e]
  have go : ∀ (t : ℝ) (l : ℕ), slide t (rung h.beat (same Φ) l - step ω Φ l) = turn (ω * -t) ^ l • (rung h.beat (same Φ) l - step ω Φ l) := fun t l => by
    rw [map_sub, rung, map_smul, h.slides, step_slide h.round, smul_sub, smul_comm]
  refine sum_norm (turn_norm θ) hK (fun l j ne => parted h.runs ne (fun t => go t l) fun t => go t j) (by have := mul_nonneg (sub_nonneg.mpr k1) δ0; linarith) fun l hl => ?_
  set v := (h.beat ^ l) (same Φ) with hv
  set u := step (T := T) ω Φ l with hu
  have n1 : ‖v - u‖ ≤ l * δ := h.near l
  have u1 : ‖u‖ = 1 := (step_norm ω l).trans h.one
  have w := h.within hl
  have n2 : ‖rung h.beat (same Φ) l - v‖ ≤ ‖v - u‖ := by
    rcases (norm_nonneg v).eq_or_lt with z | z
    · have v0 : v = 0 := norm_eq_zero.mp z.symm
      have : rung h.beat (same Φ) l = 0 := by rw [rung, ← hv, v0, smul_zero]
      rw [this, v0, sub_self, norm_zero]
      exact norm_nonneg _
    · have : rung h.beat (same Φ) l - v = ((‖v‖⁻¹ - 1 : ℝ) : ℂ) • v := by rw [rung, ← hv]; push_cast; rw [sub_smul, one_smul]
      rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos z, ← abs_mul, abs_of_pos z, sub_mul, inv_mul_cancel₀ z.ne', one_mul, ← u1, abs_sub_comm]
      exact abs_norm_sub_norm_le v u
  calc _ ≤ ‖rung h.beat (same Φ) l - v‖ + ‖v - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

include fits

omit hK in
theorem Good.alive (l : ℕ) (hl : l < K) : 0 < ‖(h.beat ^ l) (same Φ)‖ := by
  have a1 := h.near l
  have a2 := norm_sub_norm_le (step (T := T) ω Φ l) ((h.beat ^ l) (same Φ))
  rw [step_norm, h.one, norm_sub_rev] at a2
  linarith [h.within hl]

theorem Good.moment_norm (θ : ℝ) : ‖h.moment K θ‖ = 1 := by
  have k : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have i := instant_inner h.turns (h.alive fits) (turn θ) (turn θ)
  have u : turn θ * conj (turn θ) = 1 := by rw [mul_comm]; exact conj_turn θ
  rw [u, inner_self_eq_norm_sq_to_K] at i
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ k] at i
  have : ‖instant h.beat (same (T := T) Φ) K (turn θ)‖ ^ 2 = 1 := by
    have j := congrArg norm i
    rwa [norm_pow, RCLike.norm_ofReal, abs_norm, norm_one] at j
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

end fits

omit [Fact (0 < T)] in
/-- What is smaller at every label is smaller. -/
theorem as_mono {f k : AddCircle T → V} (hf : Held f) (hk : Held k) {r : ℝ} (r0 : 0 ≤ r) (le : ∀ g, ‖f g‖ ≤ r * ‖k g‖) : ‖as f‖ ≤ r * ‖as k‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have lf := hf.inner hf
  have lk := hk.inner hk
  have d := Peaked.overall_dom lf (h := fun g => ((r ^ 2 : ℝ) : ℂ) * ⟪k g, k g⟫_ℂ) (by obtain ⟨C, hC⟩ := lk; exact ⟨‖((r ^ 2 : ℝ) : ℂ)‖ * C, fun g => by rw [norm_mul]; gcongr; exact hC g⟩) fun g => by
    beta_reduce
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    have := le g
    have e : (((r ^ 2 : ℝ) : ℂ) * ((‖k g‖ : ℝ) : ℂ) ^ 2).re = (r * ‖k g‖) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_pow]
    refine le_of_le_of_eq ?_ e.symm
    rw [norm_pow, RCLike.norm_ofReal, abs_norm]
    gcongr
  rw [mul_pow, as_sq hf, as_sq hk]
  refine (Complex.re_le_norm _).trans (d.trans_eq ?_)
  rw [overall_smul _ lk, Complex.re_ofReal_mul]

omit [Fintype ι] in
/-- Each clock shows the moments of the label. -/
theorem Good.ideal_shows [Nonempty ι] (h : Good a Φ T ω δ) (hK : K ≠ 0) (hz : ‖z‖ = 1) (i : ι) : ‖whole (a i) (ideal (T := T) ω Φ K z) - z • ideal ω Φ K z‖ ≤ δ + 2 / √K := by
  have hi : ∀ t, 0 ≤ t → t < T → ‖a i t‖ ≤ 1 := fun t t0 tT => h.small t t0 tT i
  have hd := ideal_held (T := T) ω Φ K hz
  have xn : ∀ g : AddCircle T, ‖conj z * turn (ω * Anyhow.when g)‖ = 1 := fun g => by rw [norm_mul, RCLike.norm_conj, hz, turn_norm, one_mul]
  have zz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have h1 : Held fun g : AddCircle T => a i (Anyhow.when g) (Peaked.kernel K (conj z * turn (ω * Anyhow.when g)) • Φ) := by simpa using (bounded hi).pushed hd 0
  have p1 : ∀ g : AddCircle T, ‖Peaked.kernel K (conj z * turn (ω * Anyhow.when g)) • (a i (Anyhow.when g) Φ - turn (ω * Anyhow.when g) • Φ)‖ ≤ δ * ‖Peaked.kernel K (conj z * turn (ω * Anyhow.when g)) • Φ‖ := fun g => by
    rw [norm_smul, norm_smul, h.one, mul_one, mul_comm]
    gcongr
    exact h.shows _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2 i
  have p2 : ∀ g : AddCircle T, ‖(Peaked.kernel K (conj z * turn (ω * Anyhow.when g)) * (turn (ω * Anyhow.when g) - z)) • Φ‖ ≤ 2 / √K := fun g => by
    rw [norm_smul, h.one, mul_one, norm_mul, show turn (ω * Anyhow.when g) - z = z * (conj z * turn (ω * Anyhow.when g) - 1) by linear_combination (-turn (ω * Anyhow.when g)) * zz, norm_mul, hz, one_mul]
    exact Peaked.kernel_far K (xn g)
  have h2 : Held fun g : AddCircle T => Peaked.kernel K (conj z * turn (ω * Anyhow.when g)) • (a i (Anyhow.when g) Φ - turn (ω * Anyhow.when g) • Φ) := by
    obtain ⟨C, hC⟩ := hd
    exact ⟨δ * C, fun g => (p1 g).trans (by have := h.pos; gcongr; exact hC g)⟩
  have h3 : Held fun g : AddCircle T => (Peaked.kernel K (conj z * turn (ω * Anyhow.when g)) * (turn (ω * Anyhow.when g) - z)) • Φ := ⟨_, p2⟩
  have h4 : Held fun g : AddCircle T => z • Peaked.kernel K (conj z * turn (ω * Anyhow.when g)) • Φ := hd.smul z
  have e : whole (a i) (ideal (T := T) ω Φ K z) - z • ideal ω Φ K z = (as fun g => Peaked.kernel K (conj z * turn (ω * Anyhow.when g)) • (a i (Anyhow.when g) Φ - turn (ω * Anyhow.when g) • Φ)) + as fun g => (Peaked.kernel K (conj z * turn (ω * Anyhow.when g)) * (turn (ω * Anyhow.when g) - z)) • Φ := by
    rw [ideal_as, whole_as hi hd, ← as_smul _ hd, ← as_sub h1 h4, ← as_add h2 h3]
    refine congrArg as (funext fun g => ?_)
    simp only [map_smul]
    module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (as_le (by positivity) p2))
  have := as_mono h2 hd h.pos p1
  rwa [← ideal_as, ideal_norm h.one h.runs h.round hz hK, mul_one] at this

omit [Fintype ι] in
/-- What anything shows in a moment of the label. -/
theorem Good.ideal_everything (h : Good a Φ T ω δ) (hK : K ≠ 0) {B : ℝ → V →L[ℂ] V} {c s r η : ℝ} (s0 : 0 ≤ s) (sT : s < T) (r0 : 0 < r) (η0 : 0 ≤ η) (hB : ∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ c)
    (steady : ∀ t, 0 ≤ t → t < T → ‖turn (ω * t) - turn (ω * s)‖ ≤ r → ‖⟪Φ, B t Φ⟫_ℂ - ⟪Φ, B s Φ⟫_ℂ‖ ≤ η) :
    ‖⟪ideal (T := T) ω Φ K (turn (ω * s)), whole B (ideal ω Φ K (turn (ω * s)))⟫_ℂ - ⟪Φ, B s Φ⟫_ℂ‖ ≤ η + 16 * c / (K * r) := by
  set z := turn (ω * s) with hz'
  have hz : ‖z‖ = 1 := turn_norm _
  have hd := ideal_held (T := T) ω Φ K hz
  have h1 : Held fun g : AddCircle T => B (Anyhow.when g) (Peaked.kernel K (conj z * turn (ω * Anyhow.when g)) • Φ) := by simpa using (bounded hB).pushed hd 0
  have zz : conj z * z = 1 := conj_turn _
  have sq : ∀ w : ℂ, conj w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have size : ∀ t, 0 ≤ t → t < T → ‖⟪Φ, B t Φ⟫_ℂ‖ ≤ c := fun t t0 tT => by
    refine (norm_inner_le_norm _ _).trans ?_
    have := (B t).le_of_opNorm_le (hB t t0 tT) Φ
    rw [h.one, mul_one] at this
    rwa [h.one, one_mul]
  have read : Peaked.Reading fun g : AddCircle T => conj z * turn (ω * Anyhow.when g) := by
    refine ⟨fun g => by rw [norm_mul, RCLike.norm_conj, hz, turn_norm, one_mul], fun l hl => ⟨((Real.pi / (ω * l) : ℝ) : AddCircle T), -1, by norm_num, fun g => ?_⟩⟩
    have l0 : (l : ℝ) ≠ 0 := by exact_mod_cast hl
    have := h.runs
    have t : turn (ω * (Real.pi / (ω * l))) ^ l = -1 := by
      rw [turn, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
      congr 1
      rw [← mul_assoc]
      congr 1
      norm_cast
      field_simp
    rw [shifted h.round, ← mul_assoc, mul_pow _ (turn (ω * (Real.pi / (ω * l)))), t]
    ring
  have one : overall (fun g : AddCircle T => ((‖Peaked.kernel K (conj z * turn (ω * Anyhow.when g))‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    have n := ideal_norm (T := T) h.one h.runs h.round hz hK
    have i : ⟪ideal (T := T) ω Φ K z, ideal ω Φ K z⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, n]; simp
    rw [ideal_as, as_inner hd hd] at i
    rw [← i]
    refine congrArg overall (funext fun g => ?_)
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, h.one, ← sq]
    simp
  have e : ⟪ideal (T := T) ω Φ K z, whole B (ideal ω Φ K z)⟫_ℂ = overall fun g : AddCircle T => ((‖Peaked.kernel K (conj z * turn (ω * Anyhow.when g))‖ ^ 2 : ℝ) : ℂ) * ⟪Φ, B (Anyhow.when g) Φ⟫_ℂ := by
    rw [ideal_as, whole_as hB hd, as_inner hd h1]
    refine congrArg overall (funext fun g => ?_)
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, sq]
  rw [e]
  refine Peaked.sharp read hK one r0 η0 (fun g => size _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2) (size s s0 sT) fun g hg => steady _ (Anyhow.when_mem g).1 (Anyhow.when_mem g).2 ?_
  have : conj z * turn (ω * Anyhow.when g) - 1 = conj z * (turn (ω * Anyhow.when g) - z) := by linear_combination zz
  rwa [this, norm_mul, RCLike.norm_conj, hz, one_mul] at hg

/-- Whatever is asked in the universe without change is answered by the average over the labels. -/
theorem average (Φ : V) {B : ℝ → V →L[ℂ] V} {c : ℝ} (hB : ∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ c) : ⟪same (T := T) Φ, whole B (same Φ)⟫_ℂ = overall fun g : AddCircle T => ⟪Φ, B (Anyhow.when g) Φ⟫_ℂ := by
  have held : Held fun _ : AddCircle T => Φ := ⟨‖Φ‖, fun _ => le_rfl⟩
  have h1 : Held fun g : AddCircle T => B (Anyhow.when g) Φ := by simpa using (bounded hB).pushed held 0
  rw [same, whole_as hB held, as_inner held h1]

/-- In every moment every single clock shows this moment. -/
theorem Good.clocks [Nonempty ι] (h : Good a Φ T ω δ) (hK : K ≠ 0) (i : ι) (θ : ℝ) : ‖whole (a i) (h.moment K θ) - turn θ • h.moment K θ‖ ≤ (4 * (K - 1) + 1) * δ + 2 / √K := by
  have d := h.close hK θ
  have q := h.ideal_shows hK (turn_norm θ) i
  generalize h.moment K θ = m at d ⊢
  generalize ideal (T := T) ω Φ K (turn θ) = m' at d q
  have n : ‖whole (T := T) (a i)‖ ≤ 1 := whole_small fun t t0 tT => h.small t t0 tT i
  generalize whole (T := T) (a i) = X at q n ⊢
  have x : ‖X (m - m')‖ ≤ ‖m - m'‖ := by
    have := X.le_of_opNorm_le n (m - m')
    rwa [one_mul] at this
  have y : ‖turn θ • (m - m')‖ = ‖m - m'‖ := by rw [norm_smul, turn_norm, one_mul]
  have e : X m - turn θ • m = X (m - m') + (X m' - turn θ • m') - turn θ • (m - m') := by
    rw [map_sub, smul_sub]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (X (m - m')) (X m' - turn θ • m')
  linarith

/-- In every moment everything else shows what it shows at the label of this moment. -/
theorem Good.everything [Nonempty ι] (h : Good a Φ T ω δ) (hK : K ≠ 0) (fits : (K - 1) * δ < 1) {B : ℝ → V →L[ℂ] V} {c s r η : ℝ} (s0 : 0 ≤ s) (sT : s < T) (r0 : 0 < r) (η0 : 0 ≤ η) (hB : ∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ c)
    (steady : ∀ t, 0 ≤ t → t < T → ‖turn (ω * t) - turn (ω * s)‖ ≤ r → ‖⟪Φ, B t Φ⟫_ℂ - ⟪Φ, B s Φ⟫_ℂ‖ ≤ η) :
    ‖⟪h.moment K (ω * s), whole B (h.moment K (ω * s))⟫_ℂ - ⟪Φ, B s Φ⟫_ℂ‖ ≤ η + 4 * c * ((K - 1) * δ) + 16 * c / (K * r) := by
  have d := h.close hK (ω * s)
  have q := h.ideal_everything hK s0 sT r0 η0 hB steady
  have c0 : 0 ≤ c := (norm_nonneg _).trans (hB s s0 sT)
  set m := h.moment K (ω * s) with hm
  set m' := ideal (T := T) ω Φ K (turn (ω * s)) with hm'
  have n : ‖m‖ = 1 := h.moment_norm hK fits _
  have n' : ‖m'‖ = 1 := ideal_norm h.one h.runs h.round (turn_norm _) hK
  have b : ∀ v, ‖whole (T := T) B v‖ ≤ c * ‖v‖ := fun v => (whole (T := T) B).le_of_opNorm_le (whole_small hB) v
  have e : ⟪m, whole B m⟫_ℂ - ⟪Φ, B s Φ⟫_ℂ = ⟪m - m', whole B m⟫_ℂ + ⟪m', whole B (m - m')⟫_ℂ + (⟪m', whole B m'⟫_ℂ - ⟪Φ, B s Φ⟫_ℂ) := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  have p1 : ‖⟪m - m', whole B m⟫_ℂ‖ ≤ 2 * ((K - 1) * δ) * c := by
    refine (norm_inner_le_norm _ _).trans ?_
    have := b m
    rw [n, mul_one] at this
    exact mul_le_mul d this (norm_nonneg _) ((norm_nonneg _).trans d)
  have p2 : ‖⟪m', whole B (m - m')⟫_ℂ‖ ≤ c * (2 * ((K - 1) * δ)) := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [n', one_mul]
    exact (b _).trans (by gcongr)
  rw [e]
  refine (norm_add₃_le).trans ?_
  linarith

/-- **Time from real clocks.** There is one state `Φ` of the whole. It is not said that there is a law that takes states to states, nor what the spacetime is. There is at least one clock, and each clock shows the label `t`, which runs from `0` to `T`, with a mean square error of at most `δ²`. Nothing else is asked of the clocks. Let `K` be any number of moments with `(K - 1) δ < 1`. Then there is a universe without labels, with the state `same Φ`, in which each clock is one single thing `whole (a i)`. For it, and for the moments `h.moment K θ`, which are made from the hands of the clocks and from nothing else, the following holds.

* Nothing changes: the movement does nothing to the state.
* The state is exactly an equal sum of `K` moments that can be told apart perfectly.
* The movement takes each moment exactly to the next.
* In every moment every single clock shows this moment, up to `(4 (K - 1) + 1) δ + 2 / √K`.
* **In every moment everything else shows what it shows at the label of this moment.** Let `B t` be anything that can be asked at the label `t`, of size at most `c`. It can also be about several labels at once, such as what a record says about something earlier. Let its average change by at most `η` as long as the hands turn by at most `r`. Then in the moment of the label `s` its average is the one at the label `s`, up to `η + 4 c (K - 1) δ + 16 c / (K r)`.

So the whole history between `0` and `T`, for everything in it, is contained in one state in which nothing changes, and the clocks alone find it there. -/
theorem time [Nonempty ι] (h : Good a Φ T ω δ) (hK : K ≠ 0) (fits : (K - 1) * δ < 1) :
    (∀ t, slide t (same (T := T) Φ) = same Φ) ∧
    Orthonormal ℂ (fun k : Fin K => h.moment K (2 * Real.pi * (k : ℕ) / K)) ∧
    same (T := T) Φ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, h.moment K (2 * Real.pi * (k : ℕ) / K) ∧
    (∀ t θ, slide t (h.moment K θ) = h.moment K (θ + ω * t)) ∧
    (∀ i θ, ‖whole (a i) (h.moment K θ) - turn θ • h.moment K θ‖ ≤ (4 * (K - 1) + 1) * δ + 2 / √K) ∧
    ∀ (B : ℝ → V →L[ℂ] V) (c s r η : ℝ), 0 ≤ s → s < T → 0 < r → 0 ≤ η → (∀ t, 0 ≤ t → t < T → ‖B t‖ ≤ c) →
      (∀ t, 0 ≤ t → t < T → ‖turn (ω * t) - turn (ω * s)‖ ≤ r → ‖⟪Φ, B t Φ⟫_ℂ - ⟪Φ, B s Φ⟫_ℂ‖ ≤ η) →
      ‖⟪h.moment K (ω * s), whole B (h.moment K (ω * s))⟫_ℂ - ⟪Φ, B s Φ⟫_ℂ‖ ≤ η + 4 * c * ((K - 1) * δ) + 16 * c / (K * r) := by
  have held : Held fun _ : AddCircle T => Φ := ⟨‖Φ‖, fun _ => le_rfl⟩
  have rest : ∀ t, slide t (same (T := T) Φ) = same Φ := fun t => slide_as t held
  have one : ‖same (T := T) Φ‖ = 1 := (as_norm fun _ => rfl).trans h.one
  have o := apart h.turns hK (h.alive fits)
  have w := Instants.whole (M := h.beat) one hK
  simp only [mark_turn] at o w
  refine ⟨rest, o, w, fun t θ => ?_, h.clocks hK, fun B c s r η s0 sT r0 η0 hB steady => h.everything hK fits s0 sT r0 η0 hB steady⟩
  have := follows (U := (slide (T := T) (V := V) t).toContinuousLinearMap) (p := 1) (turn_norm (ω * t)) (fun v => h.ticks t v) (by rw [one_smul]; exact rest t) K (turn θ)
  rw [one_smul] at this
  show slide t (instant _ _ K (turn θ)) = instant _ _ K (turn (θ + ω * t))
  rw [turn_add]
  exact this

/-- **The better the clocks, the sharper the time.** For any wanted error `ε` and any distance `r` there are a number of moments and a quality of the clocks for which all errors in `time` are below `ε`, for things of size at most one. -/
theorem better {ε r : ℝ} (ε0 : 0 < ε) (r0 : 0 < r) : ∃ (K : ℕ) (δ₀ : ℝ), K ≠ 0 ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → (K - 1) * δ < 1 ∧ (4 * (K - 1) + 1) * δ + 2 / √K ≤ ε ∧ 4 * 1 * ((K - 1) * δ) + 16 * 1 / (K * r) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (max (16 / ε ^ 2) (32 / (ε * r))))
  have k1 : (1 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have k2 : 16 / ε ^ 2 < K := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hK
  have k3 : 32 / (ε * r) < K := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hK
  have k0 : (0 : ℝ) < K := by linarith
  refine ⟨K, min (1 / (2 * K)) (ε / (8 * K)), fun h => by rw [h, Nat.cast_zero] at k0; exact lt_irrefl _ k0, by positivity, fun δ δ0 hδ => ?_⟩
  have d1 : K * δ ≤ 1 / 2 := by
    calc K * δ ≤ K * (1 / (2 * K)) := by gcongr; exact hδ.trans (min_le_left _ _)
      _ = 1 / 2 := by field_simp
  have d2 : K * δ ≤ ε / 8 := by
    calc K * δ ≤ K * (ε / (8 * K)) := by gcongr; exact hδ.trans (min_le_right _ _)
      _ = ε / 8 := by field_simp
  have s1 : 2 / √K ≤ ε / 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr k0)]
    have : 4 / ε ≤ √K := Real.le_sqrt_of_sq_le (by rw [div_pow]; norm_num; exact k2.le)
    calc (2 : ℝ) = ε / 2 * (4 / ε) := by field_simp; ring
      _ ≤ ε / 2 * √K := by gcongr
  have s2 : 16 * 1 / (K * r) ≤ ε / 2 := by
    rw [div_lt_iff₀ (by positivity)] at k3
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨by linarith, by linarith, by linarith⟩

omit [Fintype ι] [Fact (0 < T)] in
/-- **If there is a law.** Let the state at the time `t` be `U t Φ`, for any `U`, and let the clock `i` have the same hand `b i` at all times. Then its hand at the label `t`, seen from the state `Φ`, is `b i` moved back by `U t`. If each clock shows the time up to `δ`, the clocks are good. -/
theorem lawful {U : ℝ → V ≃ₗᵢ[ℂ] V} {b : ι → V →L[ℂ] V} (one : ‖Φ‖ = 1) (small : ∀ i, ‖b i‖ ≤ 1)
    (shows : ∀ t, 0 ≤ t → t < T → ∀ i, ‖b i (U t Φ) - turn (ω * t) • U t Φ‖ ≤ δ) (runs : ω ≠ 0) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) :
    Good (fun i t => (((U t).symm.toContinuousLinearEquiv : V ≃L[ℂ] V) : V →L[ℂ] V) ∘L b i ∘L (((U t).toContinuousLinearEquiv : V ≃L[ℂ] V) : V →L[ℂ] V)) Φ T ω δ where
  one := one
  small t _ _ i := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    show ‖(U t).symm (b i (U t v))‖ ≤ 1 * ‖v‖
    rw [LinearIsometryEquiv.norm_map]
    simpa using (b i).le_of_opNorm_le (small i) (U t v)
  shows t t0 tT i := by
    have e : (U t).symm (b i (U t Φ)) - turn (ω * t) • Φ = (U t).symm (b i (U t Φ) - turn (ω * t) • U t Φ) := by
      rw [map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply]
    show ‖(U t).symm (b i (U t Φ)) - turn (ω * t) • Φ‖ ≤ δ
    rw [e, LinearIsometryEquiv.norm_map]
    exact shows t t0 tT i
  runs := runs
  round := round

#print axioms slide_as
#print axioms bounded
#print axioms whole_as
#print axioms whole_small
#print axioms hand_small
#print axioms whole_mean
#print axioms Good.common
#print axioms Good.pos
#print axioms shifted
#print axioms step_held
#print axioms step_norm
#print axioms step_zero
#print axioms step_slide
#print axioms clock_step
#print axioms parted
#print axioms lengths
#print axioms ideal_as
#print axioms ideal_held
#print axioms sum_norm
#print axioms ideal_norm
#print axioms Good.size
#print axioms slide_zero
#print axioms slide_add
#print axioms Good.ticks
#print axioms Good.follow
#print axioms Good.near
#print axioms Good.slides
#print axioms Good.turns
#print axioms Good.within
#print axioms Good.close
#print axioms Good.alive
#print axioms Good.moment_norm
#print axioms as_mono
#print axioms Good.ideal_shows
#print axioms Good.ideal_everything
#print axioms average
#print axioms Good.clocks
#print axioms Good.everything
#print axioms time
#print axioms better
#print axioms lawful
end Realclocks
