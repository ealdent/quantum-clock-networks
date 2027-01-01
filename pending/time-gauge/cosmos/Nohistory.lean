import Clockinside

/- **What the reading of a clock does without a history, and when a clock tells nothing.**

In `Clockinside.shows` the rest is asked at the mark `s`, at the place that a history has reached after the time `s`. Here the mark and the history are taken apart. And the history is left out: the state is asked at one fixed place of sizes and fields, and only the mark changes.

**What is proved.**
1. `mark_free`, `answer_free`, `start_free`: take a start in which the clock has one level only. The state with this start has one level at all sizes (`stays_level`). In this state every question about the rest has the same answer at every mark, at each place and at each moment of each history. So the clock tells nothing there. With one level, `m = 1`, all states are of this kind. `any_mark` says for every state: at the moment `s` of a history and at any mark `b`, the rest is the rest at the start at the mark `b - s`, moved for the time `s`. So as long as the moment of the history is named, the time of the movement is this moment. In `Clockinside.alone` it is not named.
2. `mark_law`: for every state and every `K ≠ 0`, at each place, the state under the condition that the clock shows the mark `b` has a slope in `b`. It is Schrödinger's equation with the energy of the rest, and one more term: the operator of the equation without time, which acts on the size and the fields. Nothing is approximated, and no history is used. For a clock made of matter in a universe with one size and no other fields, Rotondo and Nambu found an equation of this kind (2019).
3. `balance`, `current`, `flux`: so the answer to a question about the rest at one place changes with the mark at the rate that Schrödinger's equation of the rest gives, plus `(2 K)⁻¹ exp (-3 a)` times a sum of slopes of currents along the size and the fields. This is an equation of balance: in a region of sizes and fields the rest changes by its own law and by what flows through the border of the region. `Clockinside.ends` is the same thing along histories.

**What this does not show.** The balance is shown at each place. It is not added up over a region: that the sum of slopes over a region is the flow through its border is the theorem of Gauss, and it is not proved here. It is not shown when the flow through the border is small. If the clock has one level, the flow cancels the whole change that the law of the rest gives. So "the rest obeys Schrödinger's equation in the reading of the clock, in a fixed region" needs a condition on the state: the clock has to be tied to the place, so that between the two marks little of the state crosses the border. The clock is the ideal one of `Clockinside`. -/
namespace Nohistory
open scoped InnerProductSpace
open MeasureTheory Set Function Clockbeside Clockinside Everyfield Manyheavy Movingwave Historywave Mostof Fieldexists Fieldwaves
open Fieldenergy (join)

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {m n : ℕ}

/-! ### A clock with one level shows nothing -/

/-- The clock has the level `k` only. -/
def Level (k : Fin m) (w : Both m Y) : Prop := ∀ l, l ≠ k → w l = 0

/-- With one level, another mark is only another phase. -/
theorem level_hand {k : Fin m} {w : Both m Y} (h : Level k w) (ω a b : ℝ) : hand Y m ω b w = OneTime.turn (ω * (k : ℕ) * (b - a)) • hand Y m ω a w := by
  have e : ∀ s, hand Y m ω s w = ((1 / √m : ℝ) : ℂ) • OneTime.turn (ω * (k : ℕ) * s) • w k := fun s => by
    rw [hand_at, Finset.sum_eq_single k (fun l _ hl => by rw [h l hl, smul_zero]) fun hk => absurd (Finset.mem_univ k) hk]
  rw [e, e, smul_comm (OneTime.turn _), smul_smul (OneTime.turn _), ← OneTime.turn_add]
  congr 3
  ring

/-- **With one level, every question about the rest has the same answer at every mark.** -/
theorem level_same {k : Fin m} {w : Both m Y} (h : Level k w) (ω a b : ℝ) (B : Y →L[ℂ] Y) : ⟪hand Y m ω b w, B (hand Y m ω b w)⟫_ℂ = ⟪hand Y m ω a w, B (hand Y m ω a w)⟫_ℂ := by
  rw [level_hand h ω a b, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', OneTime.turn_norm]
  simp

/-- The part of a state in which the clock has the level `k`. -/
noncomputable def only (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {m : ℕ} (k : Fin m) : Both m Y →L[ℂ] Both m Y := each fun l => if l = k then ContinuousLinearMap.id ℂ Y else 0

theorem only_at (k l : Fin m) (w : Both m Y) : only Y k w l = if l = k then w l else 0 := by
  rw [only, each_at]; split_ifs <;> rfl

theorem only_level (k : Fin m) (w : Both m Y) : Level k (only Y k w) := fun l hl => by rw [only_at, if_neg hl]

theorem level_only {k : Fin m} {w : Both m Y} (h : Level k w) : only Y k w = w := PiLp.ext fun l => by
  rw [only_at]; split_ifs with e
  · rfl
  · exact (h l e).symm

/-- The energy of clock and rest does not mix the levels. -/
theorem only_joint (k : Fin m) (g : Y →L[ℂ] Y) (ω : ℝ) (w : Both m Y) : joint m g ω (only Y k w) = only Y k (joint m g ω w) := PiLp.ext fun l => by
  have e : ∀ u : Both m Y, joint m g ω u l = g (u l) + ((ω * (l : ℕ) : ℝ) : ℂ) • u l := fun _ => rfl
  rw [e, only_at, only_at, e]
  split_ifs <;> simp

section state
variable [CompleteSpace Y] {K : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {g : Y →L[ℂ] Y} {ω : ℝ} {Ψ : (Fin (n + 1) → ℝ) → Both m Y} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → Both m Y} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → Both m Y}

omit [CompleteSpace Y] in
/-- The part of a state with one level of the clock is a state too. -/
theorem only_solves (K0 : K ≠ 0) (k : Fin m) (so : Strongweak.Solves univ K metric 0 0 0 0 V (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂) :
    Strongweak.Solves univ K metric 0 0 0 0 V (content fun _ => joint m g ω) (fun q => only Y k (Ψ q)) (fun i q => only Y k (Ψ₁ i q)) fun i j q => only Y k (Ψ₂ i j q) := by
  obtain ⟨t, e⟩ := (same_equation K0).mp so
  refine (same_equation K0).mpr ⟨⟨(only Y k).continuous.comp t.cont, fun i => (only Y k).continuous.comp (t.cont₁ i), fun i j => (only Y k).continuous.comp (t.cont₂ i j), fun i q => ?_, fun i j q => ?_⟩, fun q => ?_⟩
  · exact ((only Y k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (t.slope i q)
  · exact ((only Y k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (t.slope₁ i j q)
  · have b : box₂ (fun i j q => only Y k (Ψ₂ i j q)) q = only Y k (box₂ Ψ₂ q) := by simp [box₂, map_sub, map_sum]
    rw [b, e q]
    simp only [mixed, content, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_add, only_joint, ← Complex.coe_smul, map_smul]

omit [CompleteSpace Y] in
/-- **A start with one level of the clock gives a state with one level at all sizes.** -/
theorem stays_level (K0 : K ≠ 0) (cV : Continuous V) {k : Fin m} {a₀ : ℝ} (so : Strongweak.Solves univ K metric 0 0 0 0 V (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂) (st : ∀ f, Level k (Ψ (join a₀ f)) ∧ Level k (Ψ₁ 0 (join a₀ f))) (q : Fin (n + 1) → ℝ) : Level k (Ψ q) := by
  have cE : Continuous (content (n := n) fun _ : ℝ => joint m g ω) := (content_smooth (m := 0) contDiff_const).continuous
  have h := (only_one K0 cV cE so (only_solves K0 k so) fun f => ⟨(level_only (st f).1).symm, (level_only (st f).2).symm⟩).1
  have e : Ψ q = only Y k (Ψ q) := congrFun h q
  rw [e]
  exact only_level k _

omit [CompleteSpace Y] in
/-- **In such a state the mark does not matter at any place.** Every question `B` about the rest has the same answer under the condition that the clock shows `b` as under the condition that it shows `a`. -/
theorem mark_free (K0 : K ≠ 0) (cV : Continuous V) {k : Fin m} {a₀ : ℝ} (so : Strongweak.Solves univ K metric 0 0 0 0 V (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂) (st : ∀ f, Level k (Ψ (join a₀ f)) ∧ Level k (Ψ₁ 0 (join a₀ f))) (q : Fin (n + 1) → ℝ) (a b : ℝ) (B : Y →L[ℂ] Y) :
    ⟪hand Y m ω b (Ψ q), B (hand Y m ω b (Ψ q))⟫_ℂ = ⟪hand Y m ω a (Ψ q), B (hand Y m ω a (Ψ q))⟫_ℂ :=
  level_same (stays_level K0 cV so st q) ω a b B

/-- What a state with one level says through a packet has one level. -/
theorem told_level {k : Fin m} (h : ∀ q, Level k (Ψ q)) (K R : ℝ) (q₀ p : ℝ → Fin (n + 1) → ℝ) (M : ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) : Level k (told K R q₀ p M c A Ψ s) := fun l hl => by
  unfold told
  by_cases i : Integrable fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Ψ q
  · have e := ContinuousLinearMap.integral_comp_comm (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m => Y) l) i
    show PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m => Y) l (∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Ψ q) = 0
    rw [← e]
    simp [h _ l hl]
  · rw [integral_undef i]; rfl

/-- **In such a state the mark does not matter along any history.** Take the answer along the history that starts at `z`, at the moment `s`. Every question about the rest has the same answer at the mark `b` as at the mark `a`. -/
theorem answer_free (K0 : K ≠ 0) (cV : Continuous V) {k : Fin m} {a₀ : ℝ} (so : Strongweak.Solves univ K metric 0 0 0 0 V (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂) (st : ∀ f, Level k (Ψ (join a₀ f)) ∧ Level k (Ψ₁ 0 (join a₀ f)))
    (R : ℝ) (q p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (s a b : ℝ) (B : Y →L[ℂ] Y) :
    ⟪hand Y m ω b (answer K R q p M c A Ψ z s), B (hand Y m ω b (answer K R q p M c A Ψ z s))⟫_ℂ = ⟪hand Y m ω a (answer K R q p M c A Ψ z s), B (hand Y m ω a (answer K R q p M c A Ψ z s))⟫_ℂ :=
  level_same (told_level (stays_level K0 cV so st) K R (q z) (p z) (M z) (c z) (A z) s) ω a b B

/-- **The same for a start of the kind in `Clockinside.one_time`.** The start is `exp (i K S) φ` with the slope `i K exp (i K S) φ₁`, and `φ`, `φ₁` have one level of the clock. Then along every history, at every moment, every question about the rest has the same answer at all marks. Also `m = 1` is allowed there: then the clock has one level for every start. -/
theorem start_free (K0 : K ≠ 0) (cV : Continuous V) {k : Fin m} {a₀ : ℝ} (so : Strongweak.Solves univ K metric 0 0 0 0 V (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂) {S : (Fin n → ℝ) → ℝ} {φ φ₁ : (Fin n → ℝ) → Both m Y}
    (st : ∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • φ f ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • φ₁ f) (one : ∀ f, Level k (φ f) ∧ Level k (φ₁ f))
    (R : ℝ) (q p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (s a b : ℝ) (B : Y →L[ℂ] Y) :
    ⟪hand Y m ω b (answer K R q p M c A Ψ z s), B (hand Y m ω b (answer K R q p M c A Ψ z s))⟫_ℂ = ⟪hand Y m ω a (answer K R q p M c A Ψ z s), B (hand Y m ω a (answer K R q p M c A Ψ z s))⟫_ℂ := by
  have sm : ∀ (c : ℂ) {w : Both m Y}, Level k w → Level k (c • w) := fun c w h l hl => by rw [PiLp.smul_apply, h l hl, smul_zero]
  exact answer_free K0 cV so (fun f => ⟨by rw [(st f).1]; exact sm _ (one f).1, by rw [(st f).2]; exact sm _ (sm _ (one f).2)⟩) R q p M c A z s a b B

end state

/-! ### The law in the mark, at one place -/

section law
variable {K : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {g : Y →L[ℂ] Y} {ω : ℝ} {Ψ : (Fin (n + 1) → ℝ) → Both m Y} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → Both m Y} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → Both m Y}

/-- The slope in the mark for a fixed state of clock and rest, for any clock in the sense of `Clockinside.Hand`. -/
theorem slope_of {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {H : W →L[ℂ] W} {g : Y →L[ℂ] Y} {L : ℝ → W →L[ℂ] Y} (y : Hand H g L) (w : W) (b : ℝ) : HasDerivAt (fun b => L b w) (Complex.I • (L b (H w) - g (L b w))) b := by
  have d : HasDerivAt (fun s => L s w) _ b := ((ContinuousLinearMap.restrictScalarsL ℂ W Y ℝ ℝ).hasFDerivAt.comp_hasDerivAt b (y.moves b)).clm_apply (hasDerivAt_const b w)
  refine d.congr_deriv ?_
  show (Complex.I • (L b ∘L H - g ∘L L b)) w + L b 0 = _
  simp

theorem hand_slope (m0 : m ≠ 0) (ω0 : ω ≠ 0) (g : Y →L[ℂ] Y) (w : Both m Y) (b : ℝ) : HasDerivAt (fun b => hand Y m ω b w) (Complex.I • (hand Y m ω b (joint m g ω w) - g (hand Y m ω b w))) b :=
  slope_of (hand_moves m0 ω0 g) w b

/-- **The law in the mark, without a history.** Take any state of the universe with a clock and a rest, and any place `q` of sizes and fields. The state there under the condition that the clock shows `b` changes with `b` by Schrödinger's equation of the rest, and by the operator of the equation without time: `(2 K)⁻¹ exp (-3 a) (K⁻² (∑ ∂ₓ² - ∂ₐ²) - V)`, written here with `K² V`. Nothing is approximated. -/
theorem mark_law (m0 : m ≠ 0) (ω0 : ω ≠ 0) (K0 : K ≠ 0) (so : Strongweak.Solves univ K metric 0 0 0 0 V (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂) (q : Fin (n + 1) → ℝ) (b : ℝ) :
    HasDerivAt (fun b => hand Y m ω b (Ψ q)) (-(Complex.I • g (hand Y m ω b (Ψ q))) + Complex.I • (((2 * K)⁻¹ * Real.exp (-(3 * q 0)) : ℝ) : ℂ) • (hand Y m ω b (box₂ Ψ₂ q) - ((K ^ 2 * V q : ℝ) : ℂ) • hand Y m ω b (Ψ q))) b := by
  refine (hand_slope m0 ω0 g (Ψ q) b).congr_deriv ?_
  have e := ((same_equation K0).mp so).2 q
  simp only [mixed, content, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ← Complex.coe_smul] at e
  have key : hand Y m ω b (joint m g ω (Ψ q)) = (((2 * K)⁻¹ * Real.exp (-(3 * q 0)) : ℝ) : ℂ) • (hand Y m ω b (box₂ Ψ₂ q) - ((K ^ 2 * V q : ℝ) : ℂ) • hand Y m ω b (Ψ q)) := by
    rw [e, map_add, map_smul, map_smul, map_smul, add_sub_cancel_left, smul_smul, smul_smul, mul_assoc]
    have one : (((2 * K)⁻¹ * Real.exp (-(3 * q 0)) : ℝ) : ℂ) * (((2 * K : ℝ) : ℂ) * ((Real.exp (3 * q 0) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.exp_neg]
      have := Real.exp_ne_zero (3 * q 0)
      norm_cast
      field_simp
    rw [one, one_smul]
  rw [key, smul_sub]
  abel

/-- **The balance at one place.** The answer to a question `B` about the rest, at the place `q` and under the condition that the clock shows `b`, changes with `b` by two terms. The first is the rate that Schrödinger's equation of the rest gives. The second is `(2 K)⁻¹ exp (-3 a)` times a term in which the second slopes of the state along the size and the fields stand. The potential `V` drops out. -/
theorem balance (m0 : m ≠ 0) (ω0 : ω ≠ 0) (K0 : K ≠ 0) (so : Strongweak.Solves univ K metric 0 0 0 0 V (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂) (q : Fin (n + 1) → ℝ) (b : ℝ) (B : Y →L[ℂ] Y) :
    HasDerivAt (fun b => ⟪hand Y m ω b (Ψ q), B (hand Y m ω b (Ψ q))⟫_ℂ)
      (⟪hand Y m ω b (Ψ q), B (-(Complex.I • g (hand Y m ω b (Ψ q))))⟫_ℂ + ⟪-(Complex.I • g (hand Y m ω b (Ψ q))), B (hand Y m ω b (Ψ q))⟫_ℂ
        + (((2 * K)⁻¹ * Real.exp (-(3 * q 0)) : ℝ) : ℂ) * (⟪hand Y m ω b (Ψ q), B (Complex.I • hand Y m ω b (box₂ Ψ₂ q))⟫_ℂ + ⟪Complex.I • hand Y m ω b (box₂ Ψ₂ q), B (hand Y m ω b (Ψ q))⟫_ℂ)) b := by
  have d := mark_law m0 ω0 K0 so q b
  have h := HasDerivAt.inner ℂ d ((B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt b d)
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_add, map_sub, map_neg, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- **The current.** Along each of the variables `i`, the size or a field, the term of `balance` with the second slope along `i` is the slope of a current along `i`. The current is made of the state under the condition of the mark and its first slope. -/
theorem current (so : Strongweak.Solves univ K metric 0 0 0 0 V (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂) (b : ℝ) (B : Y →L[ℂ] Y) (i : Fin (n + 1)) :
    Slope (along i) (fun q => ⟪hand Y m ω b (Ψ q), B (Complex.I • hand Y m ω b (Ψ₁ i q))⟫_ℂ + ⟪Complex.I • hand Y m ω b (Ψ₁ i q), B (hand Y m ω b (Ψ q))⟫_ℂ)
      fun q => ⟪hand Y m ω b (Ψ q), B (Complex.I • hand Y m ω b (Ψ₂ i i q))⟫_ℂ + ⟪Complex.I • hand Y m ω b (Ψ₂ i i q), B (hand Y m ω b (Ψ q))⟫_ℂ := fun q => by
  have h0 := ((hand Y m ω b).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (so.slope i q (mem_univ q))
  have h1 := (((hand Y m ω b).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (so.slope₁ i i q (mem_univ q))).const_smul Complex.I
  have a := HasDerivAt.inner ℂ h0 ((B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h1)
  have c := HasDerivAt.inner ℂ h1 ((B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h0)
  refine (a.add c).congr_deriv ?_
  simp only [Function.comp_apply, Pi.smul_apply, ContinuousLinearMap.coe_restrictScalars', zero_smul, add_zero, map_smul, inner_smul_left, inner_smul_right, Complex.conj_I]
  ring

/-- **The second term of the balance is a sum of slopes of currents**: the slopes along the fields, less the slope along the size. -/
theorem flux (ω b : ℝ) (B : Y →L[ℂ] Y) (Ψ : (Fin (n + 1) → ℝ) → Both m Y) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → Both m Y) (q : Fin (n + 1) → ℝ) :
    ⟪hand Y m ω b (Ψ q), B (Complex.I • hand Y m ω b (box₂ Ψ₂ q))⟫_ℂ + ⟪Complex.I • hand Y m ω b (box₂ Ψ₂ q), B (hand Y m ω b (Ψ q))⟫_ℂ
      = ∑ x : Fin n, (⟪hand Y m ω b (Ψ q), B (Complex.I • hand Y m ω b (Ψ₂ x.succ x.succ q))⟫_ℂ + ⟪Complex.I • hand Y m ω b (Ψ₂ x.succ x.succ q), B (hand Y m ω b (Ψ q))⟫_ℂ)
        - (⟪hand Y m ω b (Ψ q), B (Complex.I • hand Y m ω b (Ψ₂ 0 0 q))⟫_ℂ + ⟪Complex.I • hand Y m ω b (Ψ₂ 0 0 q), B (hand Y m ω b (Ψ q))⟫_ℂ) := by
  simp only [box₂, map_sub, map_sum, smul_sub, Finset.smul_sum, inner_sub_left, inner_sub_right, sum_inner, inner_sum, Finset.sum_add_distrib]
  ring

end law

/-! ### What is conditional on what along a history -/

/-- **The mark and the moment of the history are two things.** Let the content obey Schrödinger's equation along a history, with the relative error `η`. Ask the rest at the moment `s` of the history and at ANY mark `b` of the clock. The result is the rest at the start of the history at the mark `b - s`, moved by its own energy for the time `s`. So the time of the movement is always the time of the history. The mark only says which reading at the start is compared. -/
theorem any_mark [CompleteSpace Y] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {H : W →L[ℂ] W} {g : Y →L[ℂ] Y} {L : ℝ → W →L[ℂ] Y} (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (y : Hand H g L) {T η : ℝ} {x : ℝ → W} (t : Schrodinger (fun _ => H) T η x) {s : ℝ} (hs : s ∈ Icc 0 T) (b : ℝ) :
    ‖L b (x s) - (own g self).go s (L (b - s) (x 0))‖ ≤ η * ‖x 0‖ := by
  have h := shows self (y.later (b - s)) t hs
  simpa only [sub_add_cancel, add_zero] using h

#print axioms level_hand
#print axioms level_same
#print axioms only_at
#print axioms only_level
#print axioms level_only
#print axioms only_joint
#print axioms only_solves
#print axioms stays_level
#print axioms mark_free
#print axioms told_level
#print axioms answer_free
#print axioms start_free
#print axioms slope_of
#print axioms hand_slope
#print axioms mark_law
#print axioms balance
#print axioms current
#print axioms flux
#print axioms any_mark
end Nohistory
