import Nohistory

/- **If the total energy of clock and rest is sharp, the clock tells the time at every place, exactly.**

In `Clockticks` the clock is set to zero at one size of space. That is put in by hand, and the theorem holds for large `K` and for histories that start near this size. Here nothing is set. The only condition is that clock and rest together have a sharp energy `E` at one size of space, in the state and in its slope.

**What is proved.**
1. `stays_sharp`: then they have this sharp energy at all sizes and for all fields. The energy `h a` of the matter at the size `a` may be anything that does not mix different energies of clock and rest.
2. `exact_law`: if clock and rest have a sharp energy, the rest under the condition that the clock shows `b + u` is the rest under the condition that it shows `b`, moved on by its own energy for the time `u`, up to a phase.
3. `sharp_time`: so in the one state with such a start the rest obeys Schrödinger's equation in the reading of the clock, at every size and for all fields, for every `K ≠ 0` and every smooth potential, also a negative one. Nothing is approximated. No history, no packet and no large universe is needed. `all_equal`: the clock shows all marks with the same weight at every place, so the size of space does not say what time it is.
4. `sharp_start`, `two_change`: there are such starts in which the rest changes with the mark. A rest with two energies that differ by one step of the clock goes from one answer to the opposite one.

This is the idea of Page and Wootters (1983), here for the equation of a universe with one size and any number of fields.

**What this does not show.** That the energy of clock and rest together is sharp is a condition on the start. If it is not sharp, parts with different energies are added, and this law holds for each part but not for the sum (`Nohistory.mark_law` has the additional term). The rest can contain all other matter. The clock is ideal and does not act on the rest. For the rest to change, two of its energies have to differ by a multiple of the step `ω` of the clock. The time is one between the clock and the rest only: it is not tied to the size of space, and nothing is said about the age of the universe. -/
namespace Sharptotal
open scoped InnerProductSpace
open MeasureTheory Set Function Clockbeside Clockinside Everyfield Mostof Fieldexists Fieldwaves Nohistory
open Fieldenergy (join)

section state
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ} {K : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {h : ℝ → W →L[ℂ] W} {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W}

/-- A question `A` that commutes with the energy of the matter at every size makes a state out of a state. -/
theorem image_solves (K0 : K ≠ 0) (A : W →L[ℂ] W) (comm : ∀ a w, h a (A w) = A (h a w)) (so : Strongweak.Solves univ K metric 0 0 0 0 V (content h) Ψ Ψ₁ Ψ₂) :
    Strongweak.Solves univ K metric 0 0 0 0 V (content h) (fun q => A (Ψ q)) (fun i q => A (Ψ₁ i q)) fun i j q => A (Ψ₂ i j q) := by
  obtain ⟨t, e⟩ := (same_equation K0).mp so
  refine (same_equation K0).mpr ⟨⟨A.continuous.comp t.cont, fun i => A.continuous.comp (t.cont₁ i), fun i j => A.continuous.comp (t.cont₂ i j), fun i q => ?_, fun i j q => ?_⟩, fun q => ?_⟩
  · exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (t.slope i q)
  · exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (t.slope₁ i j q)
  · have b : box₂ (fun i j q => A (Ψ₂ i j q)) q = A (box₂ Ψ₂ q) := by simp [box₂, map_sub, map_sum]
    rw [b, e q]
    simp only [mixed, content, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_add, comm, ← Complex.coe_smul, map_smul]

/-- **A sharp energy stays sharp.** Let `H` be an energy that commutes with the energy of the matter at every size. If the state and its slope have the sharp energy `E` at one size `a₀`, for all fields, then the state has it everywhere. -/
theorem stays_sharp (K0 : K ≠ 0) (cV : Continuous V) (ch : ContDiff ℝ (1 : ℕ) h) {H : W →L[ℂ] W} (comm : ∀ a w, h a (H w) = H (h a w)) {E : ℂ} {a₀ : ℝ} (so : Strongweak.Solves univ K metric 0 0 0 0 V (content h) Ψ Ψ₁ Ψ₂)
    (st : ∀ f, H (Ψ (join a₀ f)) = E • Ψ (join a₀ f) ∧ H (Ψ₁ 0 (join a₀ f)) = E • Ψ₁ 0 (join a₀ f)) (q : Fin (n + 1) → ℝ) : H (Ψ q) = E • Ψ q := by
  let A : W →L[ℂ] W := H - E • ContinuousLinearMap.id ℂ W
  have hA : ∀ w, A w = H w - E • w := fun _ => rfl
  have c₁ : ∀ a w, h a (A w) = A (h a w) := fun a w => by rw [hA, hA, map_sub, comm, map_smul]
  have c₀ : ∀ a w, h a ((0 : W →L[ℂ] W) w) = (0 : W →L[ℂ] W) (h a w) := fun a w => by simp
  have cE : Continuous (content (n := n) h) := (content_smooth (m := 1) ch).continuous
  have z := (only_one K0 cV cE (image_solves K0 A c₁ so) (image_solves K0 0 c₀ so) fun f => ⟨by rw [hA, (st f).1, sub_self]; rfl, by rw [hA, (st f).2, sub_self]; rfl⟩).1
  have e : A (Ψ q) = 0 := congrFun z q
  rw [hA] at e
  exact sub_eq_zero.mp e
end state

/-! ### Clock and rest with a sharp energy together -/

section clock
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {m : ℕ} {ω E : ℝ} {g : Y →L[ℂ] Y}

/-- A sharp energy only turns the phase. -/
theorem turns {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {H : W →L[ℂ] W} {w : W} (e : H w = (E : ℂ) • w) (T : ℝ) : Schrodinger (fun _ => H) T 0 fun s => Complex.exp (-(Complex.I * (E * s : ℝ))) • w := by
  have d : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-(Complex.I * (E * s : ℝ))) • w) (-(Complex.I • H (Complex.exp (-(Complex.I * (E * s : ℝ))) • w))) s := fun s => by
    have a : HasDerivAt (fun s : ℝ => -(Complex.I * (E * s : ℝ))) (-(Complex.I * (E : ℂ))) s := by
      have := (((hasDerivAt_id s).const_mul E).ofReal_comp.const_mul Complex.I).neg
      simpa using this
    refine (a.cexp.smul_const w).congr_deriv ?_
    rw [map_smul, e, smul_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  exact ⟨_, fun s _ => (d s).continuousAt.continuousWithinAt, fun s _ => d s, rfl, fun s _ => by simp⟩

/-- The same for times that are not negative. -/
theorem law_on (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {w : Both m Y} (e : joint m g ω w = (E : ℂ) • w) (b : ℝ) {u : ℝ} (u0 : 0 ≤ u) :
    hand Y m ω (b + u) w = Complex.exp (Complex.I * (E * u : ℝ)) • (own g self).go u (hand Y m ω b w) := by
  have h := shows self ((hand_moves m0 ω0 g).later b) (turns e u) ⟨u0, le_rfl⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, map_smul, mul_zero, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul, add_zero] at h
  rw [← h, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

/-- **The exact law in the reading of the clock.** If clock and rest have a sharp energy together, then the rest under the condition that the clock shows `b + u` is the rest under the condition that it shows `b`, moved on by its own energy for the time `u`, up to a phase. The time `u` can be negative. -/
theorem exact_law (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {w : Both m Y} (e : joint m g ω w = (E : ℂ) • w) (b u : ℝ) :
    hand Y m ω (b + u) w = Complex.exp (Complex.I * (E * u : ℝ)) • (own g self).go u (hand Y m ω b w) := by
  rcases le_total 0 u with u0 | u0
  · exact law_on m0 ω0 self e b u0
  · have h := law_on m0 ω0 self e (b + u) (neg_nonneg.mpr u0)
    rw [add_neg_cancel_right] at h
    rw [h, map_smul, ← (own g self).add, add_neg_cancel, (own g self).zero, smul_smul, ← Complex.exp_add]
    have z : Complex.I * ((E * u : ℝ) : ℂ) + Complex.I * ((E * -u : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [z, Complex.exp_zero, one_smul]

/-- So every question about the rest gets at the mark `b + u` the answer that the rest at the mark `b` gives after the time `u`. -/
theorem exact_answer (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {w : Both m Y} (e : joint m g ω w = (E : ℂ) • w) (b u : ℝ) (B : Y →L[ℂ] Y) :
    ⟪hand Y m ω (b + u) w, B (hand Y m ω (b + u) w)⟫_ℂ = ⟪(own g self).go u (hand Y m ω b w), B ((own g self).go u (hand Y m ω b w))⟫_ℂ := by
  rw [exact_law m0 ω0 self e b u, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  have z : (starRingEnd ℂ) (Complex.exp (Complex.I * (E * u : ℝ))) * Complex.exp (Complex.I * (E * u : ℝ)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_add_cancel, Complex.exp_zero]
  rw [z, one_mul]

/-- **The clock shows all marks with the same weight.** -/
theorem all_equal (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {w : Both m Y} (e : joint m g ω w = (E : ℂ) • w) (b : ℝ) : m * ‖hand Y m ω b w‖ ^ 2 = ‖w‖ ^ 2 := by
  have h := marks m0 ω0 b w
  have same : ∀ u, ‖hand Y m ω (b + u) w‖ = ‖hand Y m ω b w‖ := fun u => by
    have z : ‖Complex.exp (Complex.I * (E * u : ℝ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    rw [exact_law m0 ω0 self e b u, norm_smul, z, one_mul, LinearIsometry.norm_map]
  simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

omit [CompleteSpace Y] in
/-- Which states have a sharp energy: each level `k` of the clock stands beside a state of the rest with the energy `E - ω k`. -/
theorem sharp_start {u : Fin m → Y} (h : ∀ k, g (u k) = ((E - ω * (k : ℕ) : ℝ) : ℂ) • u k) : joint m g ω (WithLp.toLp 2 u) = (E : ℂ) • (WithLp.toLp 2 u : Both m Y) := PiLp.ext fun k => by
  have e : ∀ w : Both m Y, joint m g ω w k = g (w k) + ((ω * (k : ℕ) : ℝ) : ℂ) • w k := fun _ => rfl
  rw [e, PiLp.smul_apply]
  show g (u k) + _ • u k = _ • u k
  rw [h, ← add_smul]
  congr 1
  push_cast
  ring

omit [CompleteSpace Y] in
/-- **The rest can change with the mark.** Let the rest have two states `e₀`, `e₁` with the energies `0` and `ω`, and let the clock have at least two levels. Then there is a state of both with the sharp energy `ω`, in which the chance to find the rest in `e₀ + e₁` goes from its largest value at the mark `0` to zero at the mark `π / ω`. -/
theorem two_change (m2 : 2 ≤ m) (ω0 : ω ≠ 0) {e₀ e₁ : Y} (n₀ : ‖e₀‖ = 1) (n₁ : ‖e₁‖ = 1) (o : ⟪e₀, e₁⟫_ℂ = 0) (g₀ : g e₀ = 0) (g₁ : g e₁ = (ω : ℂ) • e₁) :
    ∃ w : Both m Y, joint m g ω w = (ω : ℂ) • w ∧ (∀ b, ⟪e₀ + e₁, hand Y m ω b w⟫_ℂ = ((1 / √m : ℝ) : ℂ) * (1 + OneTime.turn (ω * b))) ∧ ⟪e₀ + e₁, hand Y m ω 0 w⟫_ℂ = ((1 / √m : ℝ) : ℂ) * 2 ∧ ⟪e₀ + e₁, hand Y m ω (Real.pi / ω) w⟫_ℂ = 0 := by
  let u : Fin m → Y := fun k => if (k : ℕ) = 0 then e₁ else if (k : ℕ) = 1 then e₀ else 0
  have hu : ∀ k, g (u k) = ((ω - ω * (k : ℕ) : ℝ) : ℂ) • u k := fun k => by
    by_cases h0 : (k : ℕ) = 0
    · simp [u, h0, g₁]
    · by_cases h1 : (k : ℕ) = 1
      · simp [u, h1, g₀]
      · simp [u, h0, h1]
  have v₀ : ⟪e₀ + e₁, e₁⟫_ℂ = 1 := by rw [inner_add_left, o, zero_add, inner_self_eq_norm_sq_to_K, n₁]; simp
  have v₁ : ⟪e₀ + e₁, e₀⟫_ℂ = 1 := by rw [inner_add_left, inner_eq_zero_symm.mp o, add_zero, inner_self_eq_norm_sq_to_K, n₀]; simp
  have law : ∀ b, ⟪e₀ + e₁, hand Y m ω b (WithLp.toLp 2 u)⟫_ℂ = ((1 / √m : ℝ) : ℂ) * (1 + OneTime.turn (ω * b)) := fun b => by
    rw [hand_at, inner_smul_right, inner_sum]
    congr 1
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have ne : i₀ ≠ i₁ := fun h => by simpa [i₀, i₁] using congrArg Fin.val h
    rw [Finset.sum_eq_add i₀ i₁ ne (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ _) h) fun h => absurd (Finset.mem_univ _) h]
    · show ⟪e₀ + e₁, OneTime.turn (ω * ((0 : ℕ) : ℝ) * b) • e₁⟫_ℂ + ⟪e₀ + e₁, OneTime.turn (ω * ((1 : ℕ) : ℝ) * b) • e₀⟫_ℂ = _
      rw [inner_smul_right, inner_smul_right, v₀, v₁]
      simp [OneTime.turn]
    · have h0 : (k : ℕ) ≠ 0 := fun h => hk.1 (Fin.ext h)
      have h1 : (k : ℕ) ≠ 1 := fun h => hk.2 (Fin.ext h)
      show ⟪e₀ + e₁, OneTime.turn (ω * (k : ℕ) * b) • u k⟫_ℂ = 0
      simp [u, h0, h1]
  refine ⟨WithLp.toLp 2 u, sharp_start hu, law, ?_, ?_⟩
  · rw [law]; simp [OneTime.turn]; norm_num
  · rw [law, mul_div_cancel₀ _ ω0, OneTime.turn, Complex.exp_pi_mul_I]; simp
end clock

/-! ### The state of the universe -/

section universe'
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {m n : ℕ} {ω E : ℝ} {g : Y →L[ℂ] Y}

/-- **The clock tells the time at every place, exactly.** Take a universe with one size and `n` fields, with any smooth potential, and for any `K ≠ 0`. The other matter is a clock and a rest that do not act on each other. Its energy `h a` at the size `a` may depend on the size, if it does not mix different energies of clock and rest. At one size `a₀` a smooth start is given in which clock and rest together have a sharp energy `E`. Then exactly one state has this start. At every place `q` of sizes and fields, every question `B` about the rest gets at the mark `b + u` the answer that the rest at the mark `b` gives after it has moved by its own energy for the time `u`. -/
theorem sharp_time (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {K : ℝ} (K0 : K ≠ 0) {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (2 * n + 2 : ℕ) V) {h : ℝ → Both m Y →L[ℂ] Both m Y} (sh : ContDiff ℝ (2 * n + 2 : ℕ) h) (comm : ∀ a w, h a (joint m g ω w) = joint m g ω (h a w)) (a₀ : ℝ)
    {φ₀ φ₁ : (Fin n → ℝ) → Both m Y} (s₀ : ContDiff ℝ (2 * n + 2 : ℕ) φ₀) (s₁ : ContDiff ℝ (2 * n + 2 : ℕ) φ₁) (sharp : ∀ f, joint m g ω (φ₀ f) = (E : ℂ) • φ₀ f ∧ joint m g ω (φ₁ f) = (E : ℂ) • φ₁ f) :
    ∃ Ψ Ψ₁ Ψ₂, Strongweak.Solves univ K metric 0 0 0 0 V (content h) Ψ Ψ₁ Ψ₂ ∧ (∀ f, Ψ (join a₀ f) = φ₀ f ∧ Ψ₁ 0 (join a₀ f) = φ₁ f) ∧
      (∀ Ψ' Ψ₁' Ψ₂', Strongweak.Solves univ K metric 0 0 0 0 V (content h) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = φ₀ f ∧ Ψ₁' 0 (join a₀ f) = φ₁ f) → Ψ' = Ψ) ∧
      ∀ q b, m * ‖hand Y m ω b (Ψ q)‖ ^ 2 = ‖Ψ q‖ ^ 2 ∧ ∀ u (B : Y →L[ℂ] Y), ⟪hand Y m ω (b + u) (Ψ q), B (hand Y m ω (b + u) (Ψ q))⟫_ℂ = ⟪(own g self).go u (hand Y m ω b (Ψ q)), B ((own g self).go u (hand Y m ω b (Ψ q)))⟫_ℂ := by
  obtain ⟨Ψ, Ψ₁, Ψ₂, so, st⟩ := every_start K0 sV (content_smooth (m := 2 * n + 2) sh) a₀ s₀ s₁
  have h1 : ContDiff ℝ (1 : ℕ) h := sh.of_le (by norm_cast; omega)
  have e := stays_sharp K0 sV.continuous h1 comm so fun f => by rw [(st f).1, (st f).2]; exact sharp f
  refine ⟨Ψ, Ψ₁, Ψ₂, so, st, fun Ψ' Ψ₁' Ψ₂' so' st' => ?_, fun q b => ⟨all_equal m0 ω0 self (e q) b, fun u B => exact_answer m0 ω0 self (e q) b u B⟩⟩
  exact (only_one K0 sV.continuous (content_smooth (m := 1) h1).continuous so' so fun f => ⟨(st' f).1.trans (st f).1.symm, (st' f).2.trans (st f).2.symm⟩).1
end universe'

#print axioms image_solves
#print axioms stays_sharp
#print axioms turns
#print axioms law_on
#print axioms exact_law
#print axioms exact_answer
#print axioms all_equal
#print axioms sharp_start
#print axioms two_change
#print axioms sharp_time
end Sharptotal
