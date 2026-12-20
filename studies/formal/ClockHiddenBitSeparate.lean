import Formal.ClockHiddenBitResult

/-!
Even a joint effect fails if it conserves either local Hamiltonian.
Pull the effect back through the isometry, once for each Hamiltonian.
The second proof uses the nonzero coupling to rescale marker energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {F K : Operator X} {e t : ℝ}

open Stationary Witness Monitor
variable {E : I → ℝ} (B : Bands K E) {u v : X → ℂ}
variable {a : ℝ}

theorem Same.left_energy (w : Same H u v) (s : SymmetricOp H) (c : Commute H K) :
    Same (joined H 0) (mark B u) (mark B v) := by
  have f (x : X → ℂ) : mark B (H x) = joined H 0 (mark B x) := by
    funext ⟨p,i⟩
    change B.part i (H x) p = H (B.part i x) p + (0:ℂ)
    rw [commute_apply _ _ (B.commute H s c i),add_zero]
  intro T t
  have h := w _ (pulled_commutes _ T _ _ s (joined_sym _ _ s Witness.zero_sym) f t)
  rwa [pull_form,pull_form] at h

omit [Fintype X] [Fintype I] in
theorem cancel_marker (E : I → ℝ) (h : a ≠ 0) :
    ((-(a:ℂ))⁻¹ • joined (0 : Operator X) (counter E a)) = joined 0 (paint E) := by
  apply LinearMap.ext
  intro x
  funext ⟨p,i⟩
  change (-(a:ℂ))⁻¹ * (0+((-(a*E i):ℝ):ℂ)*x (p,i)) = 0+(E i:ℂ)*x (p,i)
  rw [zero_add,zero_add,Complex.ofReal_neg,Complex.ofReal_mul,← neg_mul,mul_assoc,
    inv_mul_cancel_left₀ (neg_ne_zero.mpr (by exact_mod_cast h))]

theorem Same.right_energy (w : Same K u v) (s : SymmetricOp K) (h : a ≠ 0) :
    Same (joined 0 (counter E a)) (mark B u) (mark B v) := by
  have f (x : X → ℂ) : mark B (K x) = joined 0 (paint E) (mark B x) := by
    funext ⟨p,i⟩
    change B.part i (K x) p = 0 + (E i:ℂ) * B.part i x p
    rw [B.acts s,zero_add]
    rfl
  intro T t
  have r := t.smul_left (-(a:ℂ))⁻¹
  rw [cancel_marker E h] at r
  have g := w _ (pulled_commutes _ T _ _ s (joined_sym _ _ Witness.zero_sym (paint_sym E)) f r)
  rwa [pull_form,pull_form] at g

end ClockNetwork.HiddenBit
