import Clockset

/- **All histories together, at one mark of a clock that was set.**

`Clockinside.one_law` says how the answers of all good histories together change with the mark of a clock. It leaves an error, `ends`, that can be as large as the answers. `Clockset.since` says what one history shows if the clock was set at its start. Here both are put together. Ask every history at the moments `0, σ, 2σ, …` what the rest is if the clock shows the mark `i₀ σ`, and add up all answers, without saying at which moment the clock shows this mark.

**What is proved.** `one_mark`, `same_mark`: if the clock was set at the start of each history and has enough levels, the sum is what one gets from the rests at the starts, each moved on by its own energy for the time `i₀ σ`. This time is the same for all histories. The error is a small part of the weight of all starts. `not_empty`: the clock shows each of these marks with nearly the whole weight, so the sum is not small itself. `enough`: such clocks exist, for every distance `σ`, every number of moments and every error.

**What this does not show.** The clock is ideal and is set by hand. All histories are asked at the same number of moments, and each has to last that long. The marks are the multiples of `σ`. Between two marks nothing is said. -/
namespace Samemark
open scoped InnerProductSpace
open Set Mostof Mostgood Clockbeside Clockinside Clockset Allthrough Everyfield

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {m : ℕ} {ω : ℝ} {g : Y →L[ℂ] Y}

/-- The clock does not show a mark that is wrong by at least `σ` and at most `N σ` more strongly than `ε`. -/
def Sharp (m : ℕ) (ω σ ε : ℝ) (N : ℕ) : Prop := ∀ u : ℝ, σ ≤ |u| → |u| ≤ N * σ → ‖shown m ω u‖ ≤ ε

/-- For every distance of the marks, every number of moments and every error there is a rate so that all clocks with enough levels are sharp. -/
theorem enough {σ ε : ℝ} (σ0 : 0 < σ) (ε0 : 0 < ε) {N : ℕ} (N0 : 0 < N) : ∃ ω > 0, ∃ m₁ : ℕ, 0 < m₁ ∧ ∀ m ≥ m₁, Sharp m ω σ ε N := by
  have h : σ ≤ N * σ := le_mul_of_one_le_left σ0.le (by exact_mod_cast N0)
  obtain ⟨ω, ω0, m₁, m0, c⟩ := good_clock σ0 h ε0
  exact ⟨ω, ω0, m₁, m0, fun m hm u => c m hm u⟩

/-- What a clock shows that was set, at the right moment and at the wrong ones. -/
theorem wrong {σ ε η ζ : ℝ} (σ0 : 0 < σ) {N : ℕ} (sharp : Sharp m ω σ ε N) (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T : ℝ} {x : ℝ → Both m Y} (t : Schrodinger (fun _ => joint m g ω) T η x) (hT : N * σ ≤ T) (fresh : Fresh m ω ζ (x 0)) {i i₀ : ℕ} (hi : i < N) (h₀ : i₀ < N) (ne : i ≠ i₀) :
    ‖hand Y m ω (i₀ * σ) (x (i * σ))‖ ≤ (ε + η + ζ) * ‖x 0‖ := by
  have hi' : (i : ℝ) * σ ≤ N * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) σ0.le
  have h₀' : (i₀ : ℝ) * σ ≤ N * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast h₀.le) σ0.le
  have p : 0 ≤ (i : ℝ) * σ := by positivity
  have p₀ : 0 ≤ (i₀ : ℝ) * σ := by positivity
  have s := not_other m0 ω0 self t fresh ⟨p, hi'.trans hT⟩ (i₀ * σ)
  refine s.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have a : (1 : ℝ) ≤ |(i₀ : ℝ) - i| := by
    have : (1 : ℤ) ≤ |(i₀ : ℤ) - i| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast ne.symm))
    exact_mod_cast this
  have e : |(i₀ : ℝ) * σ - i * σ| = |(i₀ : ℝ) - i| * σ := by rw [← sub_mul, abs_mul, abs_of_pos σ0]
  have l : σ ≤ |(i₀ : ℝ) * σ - i * σ| := by rw [e]; exact le_mul_of_one_le_left σ0.le a
  have u : |(i₀ : ℝ) * σ - i * σ| ≤ N * σ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  linarith [sharp _ l u]

/-- The rest at the start of a history: what it is if the clock shows zero there. -/
noncomputable def first (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (m : ℕ) (ω : ℝ) (x : ℝ → Both m Y) : Y := hand Y m ω 0 (x 0)

/-- **One history, at the mark `i₀ σ`.** The answers at all moments together are the answer of the rest at the start, moved on by its own energy for the time `i₀ σ`. -/
theorem one_mark {σ ε η ζ : ℝ} (σ0 : 0 < σ) {N : ℕ} (sharp : Sharp m ω σ ε N) (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T : ℝ} {x : ℝ → Both m Y} (t : Schrodinger (fun _ => joint m g ω) T η x) (hT : N * σ ≤ T) (fresh : Fresh m ω ζ (x 0)) {i₀ : ℕ} (h₀ : i₀ < N) {B : Y →L[ℂ] Y} (B1 : ‖B‖ ≤ 1) :
    |asked (hand Y m ω) B x σ N (i₀ * σ) - (⟪(own g self).go (i₀ * σ) (first Y m ω x), B ((own g self).go (i₀ * σ) (first Y m ω x))⟫_ℂ).re| ≤ ((η + ζ) * (2 + η + ζ) + N * (ε + η + ζ) ^ 2) * ‖x 0‖ ^ 2 := by
  have p₀ : 0 ≤ (i₀ : ℝ) * σ := by positivity
  have h₀' : (i₀ : ℝ) * σ ≤ T := (mul_le_mul_of_nonneg_right (by exact_mod_cast h₀.le) σ0.le).trans hT
  have right := since m0 ω0 self t fresh ⟨p₀, h₀'⟩ (i₀ * σ)
  rw [sub_self, shown_zero (Nat.pos_of_ne_zero m0), one_smul] at right
  have size : ‖(own g self).go (i₀ * σ) (first Y m ω x)‖ ≤ ‖x 0‖ := by
    rw [LinearIsometry.norm_map, first]
    exact ((hand Y m ω 0).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hand_le m0 ω0 0))
  have near := near_square B1 right size
  have mem : i₀ ∈ Finset.range N := Finset.mem_range.mpr h₀
  have rest : |∑ i ∈ (Finset.range N).erase i₀, (⟪hand Y m ω (i₀ * σ) (x (i * σ)), B (hand Y m ω (i₀ * σ) (x (i * σ)))⟫_ℂ).re| ≤ N * (((ε + η + ζ) * ‖x 0‖) ^ 2) := by
    calc _ ≤ ∑ i ∈ (Finset.range N).erase i₀, |(⟪hand Y m ω (i₀ * σ) (x (i * σ)), B (hand Y m ω (i₀ * σ) (x (i * σ)))⟫_ℂ).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ (Finset.range N).erase i₀, ((ε + η + ζ) * ‖x 0‖) ^ 2 := Finset.sum_le_sum fun i hi => by
        have h := Finset.mem_erase.mp hi
        exact (at_most B1 _).trans (pow_le_pow_left₀ (norm_nonneg _) (wrong σ0 sharp m0 ω0 self t hT fresh (Finset.mem_range.mp h.2) h₀ h.1) 2)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast (Finset.card_erase_le).trans (Finset.card_range N).le
  rw [asked, ← Finset.add_sum_erase _ _ mem, add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add near rest).trans (le_of_eq ?_))
  ring

/-- **All histories, at the mark `i₀ σ`.** Add up the answers of all histories at all moments. The sum is what the rests at the starts answer, each moved on by its own energy for the time `i₀ σ`. This time is the same for all histories, and no moment of a history has to be named. -/
theorem same_mark {X : Type*} {σ ε η ζ : ℝ} (σ0 : 0 < σ) {N : ℕ} (sharp : Sharp m ω σ ε N) (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T : X → ℝ} {x : X → ℝ → Both m Y} {G : Finset X} (t : ∀ z ∈ G, Schrodinger (fun _ => joint m g ω) (T z) η (x z)) (hT : ∀ z ∈ G, N * σ ≤ T z) (fresh : ∀ z ∈ G, Fresh m ω ζ (x z 0)) {i₀ : ℕ} (h₀ : i₀ < N) {B : Y →L[ℂ] Y} (B1 : ‖B‖ ≤ 1) :
    |∑ z ∈ G, asked (hand Y m ω) B (x z) σ N (i₀ * σ) - ∑ z ∈ G, (⟪(own g self).go (i₀ * σ) (first Y m ω (x z)), B ((own g self).go (i₀ * σ) (first Y m ω (x z)))⟫_ℂ).re| ≤ ((η + ζ) * (2 + η + ζ) + N * (ε + η + ζ) ^ 2) * ∑ z ∈ G, ‖x z 0‖ ^ 2 := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => one_mark σ0 sharp m0 ω0 self (t z hz) (hT z hz) (fresh z hz) h₀ B1)

/-- **The clock shows the mark.** Of the weight of all starts together nearly all is found at each mark `i₀ σ`. So what `same_mark` speaks about is not small. -/
theorem not_empty {X : Type*} {σ η ζ : ℝ} (σ0 : 0 < σ) {N : ℕ} (small : η + 2 * ζ ≤ 1) (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T : X → ℝ} {x : X → ℝ → Both m Y} {G : Finset X} (t : ∀ z ∈ G, Schrodinger (fun _ => joint m g ω) (T z) η (x z)) (hT : ∀ z ∈ G, N * σ ≤ T z) (fresh : ∀ z ∈ G, Fresh m ω ζ (x z 0)) {i₀ : ℕ} (h₀ : i₀ < N) :
    (1 - η - 2 * ζ) ^ 2 * ∑ z ∈ G, ‖x z 0‖ ^ 2 ≤ ∑ z ∈ G, asked (hand Y m ω) (ContinuousLinearMap.id ℂ Y) (x z) σ N (i₀ * σ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have p₀ : 0 ≤ (i₀ : ℝ) * σ := by positivity
  have h₀' : (i₀ : ℝ) * σ ≤ T z := (mul_le_mul_of_nonneg_right (by exact_mod_cast h₀.le) σ0.le).trans (hT z hz)
  have now := pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) (shows_now m0 ω0 self (t z hz) (fresh z hz) ⟨p₀, h₀'⟩) 2
  rw [mul_pow] at now
  have sq : ∀ v : Y, (⟪v, (ContinuousLinearMap.id ℂ Y) v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
    rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]; norm_cast
  refine now.trans ?_
  rw [asked]
  simp only [sq]
  exact Finset.single_le_sum (f := fun i : ℕ => ‖hand Y m ω (i₀ * σ) (x z (i * σ))‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_range.mpr h₀)

#print axioms enough
#print axioms wrong
#print axioms one_mark
#print axioms same_mark
#print axioms not_empty
end Samemark
