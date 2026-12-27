import Formal.ClockWindowCertInverse

/-!
An integer verifier can bound the approximate inverse, approximate
defect and entrywise cosine error separately. This theorem combines
those bounds to certify positive weights for the true matrix.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open Matrix

variable {J : Type} [Fintype J] [DecidableEq J]
variable {B C M : Matrix J J ℝ} {q δ r : ℝ} {v b : J → ℝ}

theorem robust (n : rows B r) (u : 0 ≤ r) (j : rows (1-B*M) q) (w : 0 ≤ q)
    (e : 0 ≤ δ) (m : ∀ i k, |M i k-C i k| ≤ δ)
    (d : q + r * (Fintype.card J * δ) < 1) {l : ℝ}
    (g : ∀ i, l + (‖B *ᵥ b + (1-B*M) *ᵥ v - v‖ + r * (Fintype.card J * δ) * ‖v‖) /
      (1-(q + r * (Fintype.card J * δ))) < v i) :
    ∃ x : J → ℝ, C *ᵥ x = b ∧ ∀ i, l < x i := by
  have a := rounded n u e m
  have h : 1-B*C = 1-B*M + B*(M-C) := by rw [mul_sub]; abel
  refine positive (B:=B) ?_ d ?_ g
  · intro x
    rw [h,add_mulVec,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (j.action w x) (a x))
  · have k : B *ᵥ b + (1-B*C) *ᵥ v - v =
        (B *ᵥ b + (1-B*M) *ᵥ v - v) + (B*(M-C)) *ᵥ v := by
      rw [h,add_mulVec]
      abel
    rw [k]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (a v))

end ClockNetwork.WindowCert
