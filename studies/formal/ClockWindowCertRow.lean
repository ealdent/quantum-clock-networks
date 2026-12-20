import Formal.ClockWindowCertMinimum

/-!
Row sums of absolute values bound action on the vector sup norm.
Keeping the rounding error as a separate matrix gives a bound on
the exact correction without computing any exact inverse.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open Matrix

variable {J : Type} [Fintype J] [DecidableEq J]
variable {B C M : Matrix J J ℝ} {q δ r : ℝ} {v b : J → ℝ}

def rows (M : Matrix J J ℝ) (q : ℝ) := ∀ i, ∑ j, |M i j| ≤ q

def action (M : Matrix J J ℝ) (q : ℝ) := ∀ x : J → ℝ, ‖M *ᵥ x‖ ≤ q * ‖x‖

omit [DecidableEq J] in
theorem rows.action (h : rows M q) (d : 0 ≤ q) : WindowCert.action M q := by
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg d (norm_nonneg x))).mpr
  intro i
  change ‖∑ j, M i j * x j‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ j, ‖M i j * x j‖ ≤ ∑ j, |M i j| * ‖x‖ := by
      apply sum_le_sum
      intro j _
      rw [norm_mul,Real.norm_eq_abs (M i j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ ≤ q * ‖x‖ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg x)

omit [DecidableEq J] in
theorem rounded (h : rows B q) (d : 0 ≤ q) (e : 0 ≤ δ)
    (m : ∀ i j, |M i j-C i j| ≤ δ) :
    action (B * (M-C)) (q * (Fintype.card J * δ)) := by
  have g : rows (M-C) (Fintype.card J * δ) := by
    intro i
    refine (sum_le_sum (s:=univ) (fun j _ => m i j)).trans ?_
    simp
  intro x
  rw [← mulVec_mulVec,mul_assoc]
  exact (h.action d _).trans
    (mul_le_mul_of_nonneg_left (g.action (by positivity) x) d)

end ClockNetwork.WindowCert
