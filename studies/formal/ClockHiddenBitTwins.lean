import Formal.ClockHiddenBitCancel

/-!
One normalization works for the two opposite answers. Equality of expectations holds at every nonzero coupling.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {F K : Operator X} {e t : ℝ}

open Selection

theorem Same.scale {u w : X → ℂ} (h : Same H u w) (a : ℂ) :
    Same H (a • u) (a • w) := by
  intro M c
  rw [map_smul,map_smul,dot_scale_r,dot_scale_r,dot_scale_l,dot_scale_l,h M c]

structure Twins (F K P : Operator X) (e : ℝ) where
  u : X → ℂ
  v : X → ℂ
  one : weight u = 1
  two : weight v = 1
  first : Eigen F e u
  second : Eigen F e v
  yes : P u = u
  no : P v = 0
  equal : Same K u v
  full : ∀ c : ℝ, c ≠ 0 → Same (F+(c:ℂ) • K) u v

open Challenge in
theorem Block.pair (D : Block F K P e) (s : SymmetricOp F) (r : SymmetricOp K) :
    Nonempty (Twins F K P e) := by
  obtain ⟨a,b,h,k,o⟩ := D.off
  have d := D.same_k r h k
  have z : 0 < weight D.bright :=
    lt_of_le_of_ne (weight_nn _) (Ne.symm (mt (weight_zero _).mp D.one))
  have l : Challenge.amplitude D.bright = Challenge.amplitude (D.other a b) := by
    unfold Challenge.amplitude
    rw [d.norm]
  refine ⟨unit D.bright,unit (D.other a b),unit_weight _ z,
    unit_weight _ (d.norm ▸ z),D.at_free _ _,?_,?_,?_,?_,?_⟩
  · rw [Eigen,Challenge.unit,map_smul,D.other_free,smul_comm]
  · rw [Challenge.unit,map_smul,bright,D.yes]
  · rw [Challenge.unit,map_smul,o,smul_zero]
  · rw [Challenge.unit,Challenge.unit,l]
    exact d.scale _
  intro c j
  rw [Challenge.unit,Challenge.unit,l]
  exact (D.same_full s r j h k).scale _

end ClockNetwork.HiddenBit
