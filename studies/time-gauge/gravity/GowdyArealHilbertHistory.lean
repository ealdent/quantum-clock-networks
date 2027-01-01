import GowdyArealHilbertDirect
import GowdyHistoryObservable

/-! # The group-averaged Hilbert space for the joint gravity variables -/
noncomputable section
namespace ADM.Gowdy.ArealHilbert
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory
open Weyl (Time)
open Physical (fixed Sector)
open Real
open scoped InnerProductSpace

variable (e : Sign)

open ArealFree
open ArealMass (M)

/-- A slice contains all global momenta, the whole log-scale wave function,
and all translation-invariant radiation. -/
abbrev Universe := (dynamics e).Reduced

def atLog (a : ℝ) : Universe e ≃ₗᵢ[ℂ] Full := (dynamics e).read a

theorem transported (a b : ℝ) (z : Universe e) :
    (dynamics e).U a b (atLog e a z) = atLog e b z :=
  (dynamics e).read_transport a b z

theorem slices (a b : ℝ) (z : Universe e) :
    ⇑(atLog e b z) =ᵐ[volume] fun l => unitary e l a b (atLog e a z l) := by
  refine EventuallyEq.trans ?_ (direct_ae e a b (atLog e a z))
  exact Eventually.of_forall fun l =>
    congrArg (fun X : Full => X l) (transported e a b z).symm

theorem all_slices (x : ℝ → Full) (hx : ∀ a b : ℝ,
    ⇑(x b) =ᵐ[volume] fun l => unitary e l a b (x a l)) :
    ∃! z : Universe e, ∀ a, atLog e a z = x a := by
  apply (dynamics e).all_solutions x
  intro a b
  exact Lp.ext ((direct_ae e (b-a) b (x (b-a))).trans (hx (b-a) b).symm)

theorem history_average (x y : tests Full) :
    ⟪(dynamics e).classOf x,(dynamics e).classOf y⟫_ℂ =
      ∫ a : ℝ, ⟪x.val,(dynamics e).W a y.val⟫_ℂ :=
  (dynamics e).averaged_inner x y

theorem reading_average (a : ℝ) (A : Full →L[ℂ] Full) (x y : tests Full) :
    (∫ d : ℝ, ⟪x.val,(dynamics e).W d ((dynamics e).lifted a A y.val)⟫_ℂ) =
      ⟪atLog e a ((dynamics e).classOf x),A (atLog e a ((dynamics e).classOf y))⟫_ℂ :=
  (dynamics e).measured_average a A x y

#print axioms transported
#print axioms slices
#print axioms all_slices
#print axioms history_average
#print axioms reading_average

end ADM.Gowdy.ArealHilbert
