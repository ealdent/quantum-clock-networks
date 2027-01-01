import SplitNodeShiftBase

/-! Spatial generators with weighted forward and backward displacements. -/
noncomputable section
namespace ADM.Split.EvenNode
open SplitLimit TorusSpace SplitADM
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

local infixl:65 " +ₑ " => Expr.add
local infixl:70 " *ₑ " => Expr.mul

def backward : Near := eight.back

def movedBy (o : Near) : Tensor E :=
  symField (.step (.move o)) false

def movedDBy (o : Near) (a : I) : Tensor E :=
  symField (fun u => .step (.move o) (.step (.diff a r1) u)) false

def directed (o : Near) (X : Vec R) : E :=
  pairE p (fun i j => Expr.total fun k =>
    Expr.coeff (X k) *ₑ movedDBy o k i j +ₑ
    movedBy o k j *ₑ Expr.step (.diff i r1) (.coeff (X k)) +ₑ
    movedBy o i k *ₑ Expr.step (.diff j r1) (.coeff (X k)))

theorem forward_eq (X : Vec R) : directed eight X = NodeShift.spatial X := rfl

def blend (r : ℝ) (X : Vec R) : E :=
  Expr.coeff (algebraMap ℝ R r) *ₑ directed eight X +ₑ
  Expr.coeff (algebraMap ℝ R (1-r)) *ₑ directed backward X

def DB (r : ℝ) (X : Vec R) : SplitLimit.Tree Slot := .leaf (blend r X)

#print axioms backward
#print axioms movedBy
#print axioms movedDBy
#print axioms directed
#print axioms forward_eq
#print axioms blend
#print axioms DB

end ADM.Split.EvenNode
