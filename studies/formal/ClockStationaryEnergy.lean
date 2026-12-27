import Formal.ClockStationaryCondition

/-!
An energy-resolved outcome on one side of an additive stationary
pair leaves the other side in the complementary energy eigenspace.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

open Witness Selection
variable {R : Operator Y} {z x : ℝ}
variable {u : X × Y → ℂ} {v : Y → ℂ}

omit [Fintype X] [Fintype Y] in
theorem joined_parts (H : Operator X) (R : Operator Y) :
    joined H R = joined H 0 + joined 0 R := by
  ext w p
  simp [joined]

omit [Fintype X] in
theorem balance (r : SymmetricOp R) (e : Eigen (joined H R) z u) (q : Eigen R x v) :
    Eigen H (z-x) (condition v u) := by
  have d := congrArg (condition v) e
  rw [joined_parts,LinearMap.add_apply,map_add,left,right _ _ r,q,map_smul] at d
  have c : condition ((x:ℂ) • v) u = (x:ℂ) • condition v u := by
    funext i
    change dot ((x:ℂ) • v) (fun y => u (i,y)) = (x:ℂ) * dot v (fun y => u (i,y))
    rw [dot_scale_l,Complex.conj_ofReal]
  rw [c] at d
  rw [Eigen,Complex.ofReal_sub,sub_smul]
  exact eq_sub_of_add_eq d

theorem one_outcome {M N : Operator X} (h : restricted H M N)
    (r : SymmetricOp R) (e : Eigen (joined H R) z u) (q : Eigen R x v) :
    mean N (condition v u) = mean M (condition v u) := h _ _ (balance r e q)

end ClockNetwork.Stationary
