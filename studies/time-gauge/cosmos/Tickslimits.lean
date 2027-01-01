import Clockticks

/- **Four limits of `Clockticks.ticks`, and one way to widen it.**

`Clockticks.ticks` adds up the answers of a history at the moments `i σ` with `|i| < N`, and `N σ` is at most a time `t₀` that is chosen after `ε`. This file checks what the sums say without a clock, what the clock of the theorem does outside these moments, how the time `t₀` of the proof depends on the momenta that are let in, and that the sum can be taken over any finite set of moments.

**What is proved.**
1. `one_level`: with a clock of one level the sum `all_asked` is the same at every mark. So the third conclusion of `ticks` says something only through the clock.
2. `hand_again`, `asked_again`: a clock with the rate `ω` shows the mark `b + 2 π / ω` exactly as it shows `b`, at every moment. The clock of `ticks` has `ω = 1 / (2 N σ)` (`Clockbeside.good_clock`), so it repeats after the time `4 π N σ`, which is at most `4 π t₀`. A history may last longer than that. So the sums of `ticks` are sums over a window of `2 N - 1` moments around the moment zero and not over all moments of a history.
3. `lasting_small`: the least time `Nearclock.lasting` of the histories, which is the `t₀` in the proof of `ticks`, times the bound `ρ` for the momenta is at most a number that does not depend on `ρ`. In `Nearclock.near_both` the bound `ρ` grows without limit if `ε` goes to zero. So the `t₀` of the proof goes to zero with `ε`.
4. `any_moments`, `sharp_pairs`: for one history the third conclusion of `ticks` holds for the sum over any finite set of moments `i σ` at which the clock shows the moment, if the clock tells each two of them apart. The error grows with the number of moments. With a clock that repeats only after the longest history this gives the sum over all moments at which a history is followed.

**What this does not show.** It is not proved that no better `t₀` exists: only the one of the proof is looked at. The wider form of `ticks`, with the sum over all followed moments of each history, is not put together here; `any_moments` is the step for one history. -/
namespace Tickslimits
open scoped InnerProductSpace
open Set Clockbeside Clockinside Clockset Clockticks Fieldhistories
open Samemark (Sharp)

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {m : ℕ} {ω : ℝ}

/-! ### A clock with one level -/

/-- A clock with one level shows every mark as it shows the mark zero. -/
theorem hand_one (ω b : ℝ) : hand Y 1 ω b = hand Y 1 ω 0 := by
  simp [hand]

/-- **Without a clock the sums do not know the mark.** With a clock of one level the answers at all moments together are the same at every mark `b`. -/
theorem one_level (ω : ℝ) (B : Y →L[ℂ] Y) (X : ℝ → Both 1 Y) (σ : ℝ) (N : ℕ) (b : ℝ) : all_asked (hand Y 1 ω) B X σ N b = all_asked (hand Y 1 ω) B X σ N 0 := by
  simp only [all_asked, hand_one ω b]

/-! ### The clock repeats -/

/-- Whole turns change nothing. -/
theorem turn_full (θ : ℝ) (k : ℕ) : OneTime.turn (θ + k * (2 * Real.pi)) = OneTime.turn θ := by
  have h := (Complex.exp_periodic.nat_mul k) (θ * Complex.I)
  rw [OneTime.turn, OneTime.turn, ← h]
  congr 1
  push_cast
  ring

/-- **The clock shows the mark `b + 2 π / ω` as it shows `b`.** -/
theorem hand_again (ω0 : ω ≠ 0) (m : ℕ) (b : ℝ) : hand Y m ω (b + 2 * Real.pi / ω) = hand Y m ω b := by
  have e : ∀ k : Fin m, OneTime.turn (ω * (k : ℕ) * (b + 2 * Real.pi / ω)) = OneTime.turn (ω * (k : ℕ) * b) := fun k => by
    rw [← turn_full (ω * (k : ℕ) * b) k]
    congr 1
    field_simp
  simp only [hand, e]

/-- **The sums at two marks that differ by `2 π / ω` are the same**, over any moments. So if the moments of a history go on for longer than `2 π / ω`, a mark is also shown at a moment that is not the one it names. -/
theorem asked_again (ω0 : ω ≠ 0) (B : Y →L[ℂ] Y) (X : ℝ → Both m Y) (σ : ℝ) (N : ℕ) (b : ℝ) : all_asked (hand Y m ω) B X σ N (b + 2 * Real.pi / ω) = all_asked (hand Y m ω) B X σ N b := by
  simp only [all_asked, hand_again ω0]

/-! ### The least time of the proof and the bound for the momenta -/

/-- **The least time of the proof falls as the bound for the momenta grows.** `Nearclock.lasting` is the time `t₀` in the proof of `ticks`, and `ρ` is the bound for the momenta of the starts that are let in. Their product is at most a number without `ρ`. -/
theorem lasting_small {n : ℕ} (N : (Fin (n + 1) → ℝ) → ℝ) {α₁ α₂ β₂ β₁ v C₁ C₂ ρ δ : ℝ} (a₂ : α₁ ≤ α₂) (b₂ : β₂ ≤ β₁) (c0 : 0 < C₂ * N (fun _ => α₁)) (ρ0 : 0 < ρ) (up : 0 ≤ C₁ / 2 * ((v + C₂ * δ) / (v - C₂ * δ)) * (β₁ - α₁)) :
    Nearclock.lasting N α₁ α₂ β₂ β₁ v C₁ C₂ ρ δ * ρ ≤ min (α₂ - α₁) (β₁ - β₂) / (C₂ * N (fun _ => α₁)) := by
  have m0 : 0 ≤ min (α₂ - α₁) (β₁ - β₂) := le_min (by linarith) (by linarith)
  have big : ρ ≤ most α₁ β₁ v C₁ C₂ ρ δ + 1 := by
    have : ρ * 1 ≤ most α₁ β₁ v C₁ C₂ ρ δ := mul_le_mul_of_nonneg_left (Real.one_le_exp up) ρ0.le
    linarith
  have p : 0 < most α₁ β₁ v C₁ C₂ ρ δ + 1 := ρ0.trans_le big
  rw [Nearclock.lasting, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos c0 p) c0]
  have := mul_le_mul_of_nonneg_left big (mul_nonneg m0 c0.le)
  linarith

/-! ### Any finite set of moments -/

/-- A clock that is sharp up to `M` steps tells each two moments of a set apart whose moments differ by at most `M` steps. -/
theorem sharp_pairs {σ ε : ℝ} (σ0 : 0 < σ) {M : ℕ} (sharp : Sharp m ω σ ε M) {I : Finset ℤ} (span : ∀ i ∈ I, ∀ i₀ ∈ I, |i₀ - i| ≤ (M : ℤ)) : ∀ i ∈ I, ∀ i₀ ∈ I, i ≠ i₀ → ‖shown m ω (i₀ * σ - i * σ)‖ ≤ ε := fun i hi i₀ h₀ ne => by
  have a : (1 : ℝ) ≤ |(i₀ : ℝ) - i| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ne.symm)
  have b : |(i₀ : ℝ) - i| ≤ M := by exact_mod_cast span i hi i₀ h₀
  have e : |(i₀ : ℝ) * σ - i * σ| = |(i₀ : ℝ) - i| * σ := by rw [← sub_mul, abs_mul, abs_of_pos σ0]
  refine sharp _ ?_ ?_ <;> rw [e]
  · exact le_mul_of_one_le_left σ0.le a
  · exact mul_le_mul_of_nonneg_right b σ0.le

variable [CompleteSpace Y] {g : Y →L[ℂ] Y}

/-- **One history, at the mark `i₀ σ`, with any finite set `I` of moments.** At each moment `i σ` with `i` in `I` the clock shows the moment, as in the third part of `Clockticks.Tells`, and it tells each two of these moments apart up to `ε`. Then the answers at the mark `i₀ σ` at all these moments together are the answer of the rest `y₀` at the start, moved by its own energy for the time `i₀ σ`. The error grows with the number of moments. -/
theorem any_moments (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {σ ε κ : ℝ} (m0 : 0 < m) {I : Finset ℤ} (sharp : ∀ i ∈ I, ∀ i₀ ∈ I, i ≠ i₀ → ‖shown m ω (i₀ * σ - i * σ)‖ ≤ ε) {X : ℝ → Both m Y} {y₀ : Y} (size : ‖y₀‖ ≤ 2 * ‖X 0‖)
    (h : ∀ i ∈ I, ∀ b, ‖hand Y m ω b (X (i * σ)) - shown m ω (b - i * σ) • (own g self).go (i * σ) y₀‖ ≤ κ * ‖X 0‖ ∧ ‖hand Y m ω b (X (i * σ))‖ ≤ (‖shown m ω (b - i * σ)‖ + κ) * ‖X 0‖)
    {i₀ : ℤ} (h₀ : i₀ ∈ I) {B : Y →L[ℂ] Y} (B1 : ‖B‖ ≤ 1) :
    |∑ i ∈ I, (⟪hand Y m ω (i₀ * σ) (X (i * σ)), B (hand Y m ω (i₀ * σ) (X (i * σ)))⟫_ℂ).re - (⟪(own g self).go (i₀ * σ) y₀, B ((own g self).go (i₀ * σ) y₀)⟫_ℂ).re| ≤ (κ * κ + 4 * κ + I.card * (ε + κ) ^ 2) * ‖X 0‖ ^ 2 := by
  have right := (h i₀ h₀ (i₀ * σ)).1
  rw [sub_self, shown_zero m0, one_smul] at right
  have near := near_square B1 right ((LinearIsometry.norm_map _ _).trans_le size)
  have card : ((I.erase i₀).card : ℝ) ≤ I.card := by exact_mod_cast Finset.card_erase_le
  have rest : |∑ i ∈ I.erase i₀, (⟪hand Y m ω (i₀ * σ) (X (i * σ)), B (hand Y m ω (i₀ * σ) (X (i * σ)))⟫_ℂ).re| ≤ I.card * (((ε + κ) * ‖X 0‖) ^ 2) := by
    calc _ ≤ ∑ i ∈ I.erase i₀, |(⟪hand Y m ω (i₀ * σ) (X (i * σ)), B (hand Y m ω (i₀ * σ) (X (i * σ)))⟫_ℂ).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I.erase i₀, ((ε + κ) * ‖X 0‖) ^ 2 := Finset.sum_le_sum fun i hi => by
        have k := Finset.mem_erase.mp hi
        refine (at_most B1 _).trans (pow_le_pow_left₀ (norm_nonneg _) ((h i k.2 _).2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) 2)
        linarith [sharp i k.2 i₀ h₀ k.1]
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right card (sq_nonneg _)
  rw [← Finset.add_sum_erase _ _ h₀, add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add near rest).trans (le_of_eq ?_))
  ring

#print axioms hand_one
#print axioms one_level
#print axioms turn_full
#print axioms hand_again
#print axioms asked_again
#print axioms lasting_small
#print axioms sharp_pairs
#print axioms any_moments
end Tickslimits
