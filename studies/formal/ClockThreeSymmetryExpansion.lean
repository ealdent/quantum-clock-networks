import Formal.ClockThreeSymmetryReach

/-!
Six coefficients suffice in dimension at least three. The row on three distinct letters gives them directly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def form (Z : Type) [Fintype Z] (a b c u v w : ℂ) : Mat (Three Z) :=
  a • (1 : Mat (Three Z)) + b • cycle Z + c • (cycle Z * cycle Z) +
  u • relabel first + v • relabel last + w • relabel outer

def Spanned (R : Mat (Three Z)) := ∃ a b c u v w, R = form Z a b c u v w

theorem subtract (h : Invariant R) (g : Invariant D) : Invariant (R-D) :=
  fun _ p => (h _ p).sub_right (g _ p)

theorem formed (Z : Type) [Fintype Z] (a b c u v w : ℂ) :
    Invariant (form Z a b c u v w) := by
  intro M p
  have m : Commute M (1 : Mat (Three Z)) := Commute.one_right _
  exact (((((m.smul_right a).add_right ((rotating Z M p).smul_right b)).add_right
    ((back Z M p).smul_right c)).add_right ((ab Z M p).smul_right u)).add_right
    ((bc Z M p).smul_right v)).add_right ((ac Z M p).smul_right w)

theorem large (h : Invariant R) (p : i ≠ j) (q : i ≠ k) (r : j ≠ k) : Spanned R := by
  let t : Three Z := ((i,j),k)
  let f := R t
  let S := form Z (f t) (f (turn t)) (f (turn (turn t)))
    (f (first t)) (f (last t)) (f (outer t))
  refine ⟨_,_,_,_,_,_,show R = S from sub_eq_zero.mp ?_⟩
  have d := subtract h (show Invariant S from formed Z _ _ _ _ _ _)
  apply reach d _ p q r
  intro y
  by_contra e
  have b := support d e
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [S,f,t,form,CycleProbe.twice,CycleProbe.cycle,relabel,
      turn,first,last,outer,p,q,r,p.symm,q.symm,r.symm] at e

end ClockNetwork.ThreeSymmetry
