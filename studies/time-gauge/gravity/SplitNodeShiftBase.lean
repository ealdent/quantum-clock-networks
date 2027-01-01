import SplitADMBase

/-! # Spatial generator with the shift differentiated on the same grid as the fields -/
noncomputable section
namespace ADM.Split.NodeShift
open SplitLimit TorusSpace SplitADM
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

local infixl:65 " +ₑ " => Expr.add
local infixl:70 " *ₑ " => Expr.mul

/-- Use only nodal values of the shift, retaining the separated metric stencil. -/
def spatial (X : Vec R) : E :=
  pairE p (fun i j => Expr.total fun k =>
    Expr.coeff (X k) *ₑ movedD k i j +ₑ moved k j *ₑ Expr.step (.diff i r1) (.coeff (X k)) +ₑ
    moved i k *ₑ Expr.step (.diff j r1) (.coeff (X k)))

def DS (X : Vec R) : SplitLimit.Tree Slot := .leaf (spatial X)

#print axioms spatial
#print axioms DS

end ADM.Split.NodeShift
