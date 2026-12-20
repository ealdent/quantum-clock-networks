import Formal.ClockFiniteDialArc

/-!
Add one half-period to the current time window. Averaging the old
point with its translate annihilates one frequency and preserves every
earlier cancellation. The frequencies need no common period.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {G : Type} (ω : G → ℝ)

def length (S : Finset G) := ∑ i ∈ S, delay (ω i)

theorem cancel (h : ∀ i, ω i ≠ 0) (S : Finset G) :
    ∃ z ∈ body ω (length ω S), ∀ i ∈ S, z i = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨point ω 0,subset_convexHull ℝ _ ⟨0,by simp [length],rfl⟩,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨z,g,w⟩ := ih
    have m : length ω (insert j S) = length ω S + delay (ω j) := by
      rw [length,sum_insert hj,add_comm]
      rfl
    rw [m]
    have p := shift ω (delay_nn (ω j)) g
    have q := longer ω (le_add_of_nonneg_right (delay_nn (ω j))) g
    have e := convex_convexHull ℝ _ q p (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    refine ⟨_,e,?_⟩
    intro i b
    change (1/2:ℝ) • z i + (1/2:ℝ) • (z i * rotation (ω i) (delay (ω j))) = 0
    rcases mem_insert.mp b with rfl|k
    · rw [reversed (h _),mul_neg_one,smul_neg,add_neg_cancel]
    rw [w i k,zero_mul,smul_zero,add_zero]

theorem origin [Fintype G] (h : ∀ i, ω i ≠ 0) : 0 ∈ body ω (length ω univ) := by
  obtain ⟨z,g,w⟩ := cancel ω h univ
  rwa [show z = 0 from funext fun i => w i (mem_univ _)] at g

end ClockNetwork.FiniteDial
