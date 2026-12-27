import Formal.ClockBatchReadBorn
import Formal.ClockBatchReadRelabel

/-!
Allocate the first test and the conditional continuation to disjoint sets of ports. Indexed sums record which block each port belongs to.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BatchRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (mat op)
open scoped ComplexOrder MatrixOrder Matrix Kronecker ComplexConjugate
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {T : Operator X} {M N : Operator Y} {A ρ : Mat X} {B σ : Mat Y}
variable {F : X → ℝ} {G : Y → ℝ}
variable {P : Operator (I → X)} {Q R : Operator (J → X)}

local instance (priority := 2000) : DecidableEq (I ⊕ J) := fun a b => Classical.propDecidable (a=b)

def split (I J X : Type) := Equiv.sumArrowEquivProdArrow I J X

def attach (P : Operator (I → X)) (Q R : Operator (J → X)) :=
  relabel (split I J X) (branch P Q R)

omit [Fintype X] in
theorem energy (I J : Type) [Fintype I] [Fintype J] (F : X → ℝ) :
    RayFrame.energy (I ⊕ J) F =
      jointEnergy (RayFrame.energy I F) (RayFrame.energy J F) ∘ (split I J X) := by
  funext x
  rw [RayFrame.energy,Fintype.sum_sum_type]
  rfl

theorem works (p : Fits P) (q : Fits Q) (r : Fits R) : Fits (attach P Q R) := by
  refine ⟨legal (split I J X) (valid p.1 q.1 r.1),fun L => ?_⟩
  exact transports (split I J X) (energy I J L) (conserved (p.2 L) (q.2 L) (r.2 L))

omit [Fintype X] in
theorem density (a : I → Mat X) (b : J → Mat X) :
    joint (Sum.elim a b) =
      (joint a ⊗ₖ joint b).submatrix (split I J X) (split I J X) := by
  ext x y
  rw [RayFrame.joint,Fintype.prod_sum_type]
  rfl

theorem assemble (p : Fits P) (q : Fits Q) (r : Fits R) :
    ∃ M : Operator (I ⊕ J → X), Fits M ∧ ∀ (a : I → Mat X) (b : J → Mat X),
      State (RayFrame.joint a) →
      RayFrame.read M (Sum.elim a b) = RayFrame.read P a * RayFrame.read Q b +
        (1 - RayFrame.read P a) * RayFrame.read R b := by
  refine ⟨attach P Q R,works p q r,fun a b h => ?_⟩
  rw [RayFrame.read,density,attach,born,evaluate p.1 h]
  rfl

end ClockNetwork.BatchRead
