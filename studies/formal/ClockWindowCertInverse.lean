import Formal.ClockWindowCertRow

/-!
If the preconditioned system differs from the identity by a strict
contraction, the exact square matrix is injective and thus surjective.
An approximate fixed point bounds the component error of its solution.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open Matrix

variable {J : Type} [Fintype J] [DecidableEq J]
variable {B C M : Matrix J J ℝ} {q δ r : ℝ} {v b : J → ℝ}

theorem onto (h : action (1-B*C) q) (d : q < 1) :
    Function.Surjective C.mulVecLin := by
  apply LinearMap.injective_iff_surjective.mp
  intro x y e
  change C *ᵥ x = C *ᵥ y at e
  have g := h (x-y)
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec,mulVec_sub C,e,sub_self,
    mulVec_zero,sub_zero] at g
  by_contra k
  have l := mul_lt_mul_of_pos_right d (norm_pos_iff.mpr (sub_ne_zero.mpr k))
  linarith

theorem correction (h : action (1-B*C) q) (d : q < 1)
    (g : ‖B *ᵥ b + (1-B*C) *ᵥ v - v‖ ≤ r) :
    ∃ x : J → ℝ, C *ᵥ x = b ∧ ‖x-v‖ ≤ r/(1-q) := by
  obtain ⟨x,s⟩ := onto h d b
  change C *ᵥ x = b at s
  refine ⟨x,s,(le_div_iff₀ (sub_pos.mpr d)).mpr ?_⟩
  have j : x-v = (1-B*C) *ᵥ (x-v) + (B *ᵥ b + (1-B*C) *ᵥ v - v) := by
    rw [mulVec_sub,sub_mulVec,one_mulVec,← mulVec_mulVec,s]
    abel
  have k := (norm_add_le _ _).trans (add_le_add (h (x-v)) g)
  rw [← j] at k
  linarith

theorem positive (h : action (1-B*C) q) (d : q < 1)
    (g : ‖B *ᵥ b + (1-B*C) *ᵥ v - v‖ ≤ r)
    {l : ℝ} (u : ∀ i, l + r/(1-q) < v i) :
    ∃ x : J → ℝ, C *ᵥ x = b ∧ ∀ i, l < x i := by
  obtain ⟨x,s,j⟩ := correction h d g
  refine ⟨x,s,fun i => ?_⟩
  have a := (norm_le_pi_norm (x-v) i).trans j
  rw [Pi.sub_apply,Real.norm_eq_abs] at a
  linarith [(abs_le.mp a).1,u i]

end ClockNetwork.WindowCert
