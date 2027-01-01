import Instancetwo
import Instanceticks

/- **One universe and one start for which `Tworeadings.two_readings` says something.**

The universe and the numbers are those of `Instanceticks`: one field, only the energy of empty space, the clock set at the size `0`. The matter, the two questions and the step are those of `Instancetwo`. There are `N = 3` steps, and the questions are written at the steps `1` and `2`.

**What is proved.** `met`. All hypotheses of `two_readings` hold together for these numbers. For every error `e` there are a clock, a slab, a `K`, the state, and one start `x` with a positive weight that is followed by the clock (`Drivensteps.Follows`). At this start the memories are blank beside a multiple `z₀` of the matter of the whole start. Ask once, at the mark of the step `2`, what the memories show. They show each first answer `a` together with the second answer `0` with one quarter of the whole weight `‖z₀‖²`, up to the part `e` of the weight of the start. So the second answer `0` has the chance one half. Without the first question it would be sure (`Instancetwo.without_first`). The first question has changed the answer to the second one, as quantum theory says, in a state without time.

**What this does not show.** No number for the clock, the slab or `K` is computed. -/
namespace Universetwo
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldhistories Allthrough Likeours Fieldexists Anystart Clockbeside Clockinside Nearsize Nearstarts Clockset Fieldway Backwards Anydirection Clockback Wholehistory Clockbothways Zeromark Clockticks Evenclock Clockacts Statecarried Drivensteps Twomemories Tworeadings Instancetwo
open Instanceticks (pot width width_even width_wide delta_fits one_heavy)
open Samemark (first)
open Fieldenergy (join)

theorem three : 0 < 3 := by norm_num

theorem plus_ne : plus ≠ 0 := fun h => by
  have e := plus_norm
  rw [h] at e
  norm_num at e

/-- For a multiple of the start each first answer together with the second answer `0` has one quarter of the weight. -/
theorem quarter (c : ℂ) (a : Fin 2) : ‖side 0 (between (fun _ => flip) 1 2 (spot a (done (fun _ => flip) 1 (c • plus))))‖ ^ 2 = ‖c • plus‖ ^ 2 / 4 := by
  rw [map_smul, map_smul, map_smul, map_smul, norm_smul, norm_smul, mul_pow, mul_pow, with_first, plus_norm]
  ring

/-- **The hypotheses of `two_readings` are met together, and it speaks about a start with a positive weight.** -/
theorem met : ∃ (R c₀ t₀ : ℝ) (t0 : 0 < t₀), 0 < R ∧ 0 < c₀ ∧ ∀ e : ℝ, 0 < e → ∃ (h : ℕ) (h0 : 0 < h) (d τ K : ℝ), 0 < d ∧ ∃ q p M c A q' p' M' c' A', ∃ Ψ : (Fin (1 + 1) → ℝ) → Both (16 * 3 * h) (Kept 2 2 Two), (∀ f, Ψ (join 0 f) = set (16 * 3 * h) (blank 2 2 Two plus)) ∧
    ∃ x X Q₀ i j z₀, 0 < heft K R width Ψ x ∧
      Follows pot (energy (turns three) h0 (div_pos t0 three_pos) (done (recording (fun _ => flip) spot_q side_q 1 2))) (done (recording (fun _ => flip) spot_q side_q 1 2)) (rate (16 * 3) (t₀ / 3)) (-2) 2 0 t₀ width (Real.exp (-31)) τ R e (t₀ / 3) 3 q p M c A q' p' M' c' A' K Ψ x X Q₀ i j ∧
      first (Kept 2 2 Two) (16 * 3 * h) (rate (16 * 3) (t₀ / 3)) X = blank 2 2 Two z₀ ∧ (∃ c : ℂ, z₀ = c • plus) ∧
      (1 - e) * heft K R width Ψ x ≤ all_asked (hand (Kept 2 2 Two) (16 * 3 * h) (rate (16 * 3) (t₀ / 3))) (ContinuousLinearMap.id ℂ _) X (t₀ / 3) 3 (((2 : ℤ) : ℝ) * (t₀ / 3)) ∧
      |all_asked (hand (Kept 2 2 Two) (16 * 3 * h) (rate (16 * 3) (t₀ / 3))) (ContinuousLinearMap.id ℂ _) X (t₀ / 3) 3 (((2 : ℤ) : ℝ) * (t₀ / 3)) - ‖z₀‖ ^ 2| ≤ e * heft K R width Ψ x ∧
      ∀ a : Fin 2, |all_asked (hand (Kept 2 2 Two) (16 * 3 * h) (rate (16 * 3) (t₀ / 3))) (memories (a.succ, 1)) X (t₀ / 3) 3 (((2 : ℤ) : ℝ) * (t₀ / 3)) - ‖z₀‖ ^ 2 / 4| ≤ e * heft K R width Ψ x := by
  obtain ⟨R, c₀, R0, c0, H⟩ := two_readings (n := 1) (u := 2) (v := 2) (Z := Two) (U := fun _ => (1 : ℝ)) (Q := fun _ => (0 : ℝ)) contDiff_const contDiff_const (Λ := 1) (D := 0) (L := 0) (k := 0) (fun _ => le_rfl) (fun _ => le_rfl) le_rfl le_rfl one_pos
    (α := -3) (α₁ := -2) (α₂ := -1) (β₂ := 1) (β₁ := 2) (β := 3) (a₀ := 0) (R₀ := 1) (r := 8) (by positivity) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) zero_le_one (by norm_num)
    (S := fun _ => (0 : ℝ)) (z := fun _ => plus) (z₁ := fun _ => (0 : Two)) contDiff_const contDiff_const contDiff_const ⟨0, by simp, Or.inl plus_ne⟩ width_even width_wide
  obtain ⟨t₀, t0, H⟩ := H (Real.exp (-31)) 1 (Real.exp_pos _) delta_fits one_pos
  refine ⟨R, c₀, t₀, t0, R0, c0, fun e e0 => ?_⟩
  obtain ⟨h₁, H⟩ := H 3 three (t₀ / 3) (div_pos t0 three_pos) (by push_cast; linarith) e e0
  obtain ⟨d, d0, H⟩ := H (h₁ + 1) h₁.succ_pos (Nat.le_succ h₁)
  obtain ⟨q, p, M, c, A, q', p', M', c', A', K, -, H⟩ := H d d0 le_rfl (t₀ / 3) (div_pos t0 three_pos) le_rfl
  obtain ⟨-, Ψ, Ψ₁, Ψ₂, -, st, -, there, H⟩ := H K le_rfl (fun _ => flip) spot side spot_q side_q 1 2 one_pos one_lt_two
  obtain ⟨G, hG, sum, -, z₀, X, Q₀, i, j, said, begin, keep, all⟩ := H 0 0
  obtain ⟨x, hx, heavy⟩ := one_heavy (lt_of_lt_of_le (mul_pos (by positivity) there) sum)
  obtain ⟨c₁, hc⟩ := only_plus (keep (side 0) (fun _ => ⟨side_plus, map_zero _⟩) x hx)
  have H := all {x} (Finset.singleton_subset_iff.mpr hx) 2 (Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩)
  refine ⟨h₁ + 1, h₁.succ_pos, d, t₀ / 3, K, d0, q, p, M, c, A, q', p', M', c', A', Ψ, fun f => by simpa using (st f).1, start K R 0 0 x, X x, Q₀ x, i x, j x, z₀ x, heavy, said x hx, begin x hx, ⟨c₁, hc⟩, ?_, ?_, fun a => ?_⟩
  · simpa only [Finset.sum_singleton] using H.1
  · simpa only [Finset.sum_singleton] using H.2.1
  · have w := H.2.2.2.2 le_rfl a 0
    simp only [Finset.sum_singleton] at w
    rw [hc, quarter] at w
    rw [hc]
    exact w

#print axioms three
#print axioms plus_ne
#print axioms quarter
#print axioms met
end Universetwo
