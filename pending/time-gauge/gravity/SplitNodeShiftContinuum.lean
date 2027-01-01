import SplitNodeShiftBase
import SplitLaplaceContinuum

/-! # The nodal shift has the same continuum Lie derivative and Poisson brackets -/
noncomputable section
namespace ADM.Split.NodeShift
open SplitLimit TorusSpace SplitADM
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem val_eq (x : Data) (X : Vec R) : val x (spatial X) = val x (SplitADM.shift X) := by
  simp only [val, spatial, SplitADM.shift, pairE, Expr.value_total, Expr.value]
  rfl

theorem val_spatial (x : Data) (X : Vec R) :
    val x (spatial X) = pair (momentum x) (lie chart X (metric x)) :=
  (val_eq x X).trans (val_shift x X)

theorem continuum (X : Vec R) : (DS X).continuum = (D X).continuum := by
  funext x
  exact congrArg avg (val_eq x X)

theorem continuum_DC (X : Vec R) (f : R) :
    (SplitLimit.Tree.fork (DS X) (Laplace.CE f)).continuum =
      (C (lapseRate X f)).continuum :=
  (Tree.fork_congr (continuum X) (Laplace.continuum f)).trans (DC X f)

theorem continuum_DC_centered (X : Vec R) (f : R) :
    (SplitLimit.Tree.fork (DS X) (C f)).continuum = (C (lapseRate X f)).continuum :=
  (Tree.fork_congr (u := C f) (continuum X) rfl).trans (DC X f)

theorem continuum_DD (X Y : Vec R) :
    (SplitLimit.Tree.fork (DS X) (DS Y)).continuum = (D (chart.br X Y)).continuum :=
  (Tree.fork_congr (continuum X) (continuum Y)).trans (DD X Y)

#print axioms val_eq
#print axioms val_spatial
#print axioms continuum
#print axioms continuum_DC
#print axioms continuum_DC_centered
#print axioms continuum_DD

end ADM.Split.NodeShift
