import SplitEvenNodeBase
import SplitNodeShiftContinuum

/-! The continuum spatial field is unchanged for every fixed real weight. -/
noncomputable section
namespace ADM.Split.EvenNode
open SplitLimit TorusSpace SplitADM
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

theorem val_directed (x : Data) (o : Near) (X : Vec R) :
    val x (directed o X) = val x (SplitADM.shift X) := by
  simp only [val, directed, SplitADM.shift, pairE, Expr.value_total, movedDBy, movedBy,
    movedD, moved, symField, Expr.value]
  rfl

theorem val_eq (x : Data) (r : ℝ) (X : Vec R) :
    val x (blend r X) = val x (SplitADM.shift X) := by
  change algebraMap ℝ R r * val x (directed eight X) +
    algebraMap ℝ R (1-r) * val x (directed backward X) = _
  rw [val_directed, val_directed, ← add_mul, ← map_add, show r + (1-r) = 1 by ring,
    map_one, one_mul]

theorem val_blend (x : Data) (r : ℝ) (X : Vec R) :
    val x (blend r X) = pair (momentum x) (lie chart X (metric x)) :=
  (val_eq x r X).trans (val_shift x X)

theorem continuum (r : ℝ) (X : Vec R) : (DB r X).continuum = (D X).continuum := by
  funext x
  exact congrArg avg (val_eq x r X)

theorem continuum_DC (r : ℝ) (X : Vec R) (f : R) :
    (SplitLimit.Tree.fork (DB r X) (Laplace.CE f)).continuum =
      (C (lapseRate X f)).continuum :=
  (Tree.fork_congr (continuum r X) (Laplace.continuum f)).trans (DC X f)

theorem continuum_DC_centered (r : ℝ) (X : Vec R) (f : R) :
    (SplitLimit.Tree.fork (DB r X) (C f)).continuum = (C (lapseRate X f)).continuum :=
  (Tree.fork_congr (u := C f) (continuum r X) rfl).trans (DC X f)

theorem continuum_DD_mixed (r s : ℝ) (X Y : Vec R) :
    (SplitLimit.Tree.fork (DB r X) (DB s Y)).continuum = (D (chart.br X Y)).continuum :=
  (Tree.fork_congr (continuum r X) (continuum s Y)).trans (DD X Y)

theorem continuum_DD (r : ℝ) (X Y : Vec R) :
    (SplitLimit.Tree.fork (DB r X) (DB r Y)).continuum = (D (chart.br X Y)).continuum :=
  continuum_DD_mixed r r X Y

#print axioms val_directed
#print axioms val_eq
#print axioms val_blend
#print axioms continuum
#print axioms continuum_DC
#print axioms continuum_DC_centered
#print axioms continuum_DD_mixed
#print axioms continuum_DD

end ADM.Split.EvenNode
