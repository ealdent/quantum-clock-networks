import Formal.ClockChallengeMass

/-!
A bounded test is the conditional upper tail within a coset.
Its drop is the conditional probability of one child coset.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n : ℕ}

variable (p : Law I) (g : Fin n → ℝ)
def test (j : Fin n) (x : ℝ) := p.mass (tailSet g j x) 0 / block p g j.val x
def ratio (j : Fin n) (x : ℝ) := block p g (j.val+1) x / block p g j.val x

theorem test_range (j : Fin n) (x : ℝ) : test p g j x ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (mass_nn p _) (mass_nn p _),
    div_le_one_of_le₀ (monotone_mass p (within j x)) (mass_nn p _)⟩

theorem ratio_nn (j : Fin n) (x : ℝ) : 0 ≤ ratio p g j x :=
  div_nonneg (mass_nn p _) (mass_nn p _)

theorem drop (t : Independent g) (j : Fin n) (x : ℝ) :
    test p g j x - test p g j (x+g j) = ratio p g j x := by
  unfold test ratio block
  rw [split_tail j x,add_mass p (separate j x t),← same j x,
    ← sub_div,add_sub_cancel_right]

theorem ratio_mean (t : Independent g) (j : Fin n) {δ : ℝ} (h : p.closeBy (g j) δ) :
    ∑ i, p.prob i * ratio p g j (p.level i) ≤ δ := by
  simpa only [drop p g t] using test_bound h (test p g j) (test_range p g j)

end ClockNetwork.Challenge
