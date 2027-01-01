import SplitOdd
import SplitSpatialObstruction
import SplitLimitReplace

/-! # A centered ADM expression for torus translations -/
noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace
open SplitWick.Domain.Spatial (Translation)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

/-- Use the two immediate opposite neighbors in each direction. This term
represents the full continuum shift when X is constant. -/
def centered (X : Vec R) : E :=
  pairE p (fun i j => Expr.total fun k => .mul (.coeff (X k)) (dq r1 k i j))

theorem val_centered (x : Data) {X : Vec R} (h : Translation X) :
    val x (centered X) = val x (shift X) := by
  have hsum (f : I → E) : val x (Expr.total f) = ∑ i, val x (f i) :=
    Expr.value_total torusModel x f
  have hmul (a b : E) : val x (.mul a b) = val x a * val x b := rfl
  have hadd (a b : E) : val x (.add a b) = val x a + val x b := rfl
  have hc (a : R) : val x (.coeff a) = a := rfl
  simp only [centered,shift,pairE,hsum,hmul,hadd,hc,h.d,val_dq,val_movedD,mul_zero,add_zero]

theorem centered_continuum {X : Vec R} (h : Translation X) :
    (SplitLimit.Tree.leaf (centered X)).continuum =
      (SplitLimit.Tree.leaf (shift X)).continuum := by
  funext x
  exact congrArg avg (val_centered x h)

#print axioms centered
#print axioms val_centered
#print axioms centered_continuum
end ADM.SplitADM
