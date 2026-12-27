import Formal.ClockFiniteDialBeats

/-!
If the proposed time window were too short, one centered cosine
would dominate the other at every noncentral sample. The central
sample alone cannot make even one of the two averages vanish.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {I A : Type} [Fintype A] {E : I → ℝ} {a : ℝ} (R : Rule E a A)

open Real

theorem Rule.span {i j k l : I} (f : i ≠ j) (g : k ≠ l)
    {x y : ℝ} (u : |a*(E i-E j)| = x) (v : |a*(E k-E l)| = y)
    (p : 0 < x) (q : x < y) (L H : ℝ) (w : ∀ t, R.time t ∈ Set.Icc L H) :
    4*π ≤ (x+y)*(H-L) := by
  let m := (H+L)/2
  let d := fun t => |R.time t-m|
  have r := R.centered f m
  have s := R.centered g m
  rw [u] at r
  rw [v] at s
  by_contra! b
  have h (t : A) (z : d t ≠ 0) : cos (y*d t) < cos (x*d t) := by
    have j : d t ≤ (H-L)/2 := by
      unfold d m
      exact abs_le.mpr ⟨by linarith [(w t).1],by linarith [(w t).2]⟩
    have i := mul_le_mul_of_nonneg_left j (show 0 ≤ x+y by linarith)
    exact cosine_gap p q (lt_of_le_of_ne (abs_nonneg _) (Ne.symm z)) (by linarith)
  have z : ∃ t, d t ≠ 0 := by
    by_contra! a
    change ∑ t, R.prob t * cos (x*d t) = 0 at r
    simp [a,R.total] at r
  obtain ⟨t,z⟩ := z
  have lt : (∑ t, R.prob t * cos (y*d t)) < ∑ t, R.prob t * cos (x*d t) := by
    refine Finset.sum_lt_sum ?_ ⟨t,mem_univ _,mul_lt_mul_of_pos_left (h t z) (R.positive t)⟩
    intro t _
    by_cases c : d t = 0
    · simp [c]
    exact mul_le_mul_of_nonneg_left (h t c).le (R.positive t).le
  exact (s.trans r.symm).not_lt lt

end ClockNetwork.FiniteDial
