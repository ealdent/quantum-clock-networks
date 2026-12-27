import Formal.ClockOnsetFrequencies

/-!
From any observation interval choose a finite grid for a target.
The same grid and amplification work for all bounded mode counts,
without common frequencies or shared Hilbert spaces.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

theorem three (k n : ℕ) : gain k n ≤ 3^n := by
  induction n generalizing k with
  | zero => cases k <;> simp [gain]
  | succ n ih =>
    cases k with
    | zero => rw [gain]; positivity
    | succ k =>
      rw [gain]
      split
      · exact one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith [ih k,ih (k+1)]

theorem finite_grid (K : ℕ) {x y : ℝ} (j : x < y) (t : ℝ) :
    ∃ (A : Finset ℝ) (C : ℝ), (∀ s ∈ A, s ∈ Set.Icc x y) ∧
      A.card ≤ K ∧ 0 < C ∧
      ∀ {Λ : Finset ℝ} {p : ℝ → ℝ} {ε : ℝ}, Limited Λ p → Λ.card ≤ K →
        0 ≤ ε → (∀ s ∈ A, |p s| ≤ ε) → |p t| ≤ C*ε := by
  obtain ⟨T,h,n,r,z⟩ := query K x y t j
  refine ⟨(range K).image (point T h),(3:ℝ)^n,?_,card_image_le.trans_eq (card_range _),
    by positivity,?_⟩
  · intro s q
    obtain ⟨i,u,rfl⟩ := mem_image.mp q
    exact z i (mem_range.mp u)
  intro Λ p ε a v w q
  rw [← r]
  exact (a.grid T h (ε:=ε) (fun m l =>
    q _ (mem_image_of_mem _ (mem_range.mpr (l.trans_le v)))) n).trans
    (mul_le_mul_of_nonneg_right (three _ _) w)

end ClockNetwork.Onset
