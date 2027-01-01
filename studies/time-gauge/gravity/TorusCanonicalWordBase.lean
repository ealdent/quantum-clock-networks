import TorusCanonicalSurface
import SliceHorizonCoherent
import SlicePointerProtocol
/-! # Finite words in a pair of rational TT tables -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


/-- Trial in the normalization of the graph horizon experiment. -/
def pair (b : Trial) :
    Pairing (angle b.test.T b.index b.test.F) :=
  pairing b.test.space b.admissible b.index b.test.F

def source (b : Trial) (j : Bool) := if j then b.detector else b.standard

/-- The control units include the reference mode frequency and its sign. -/
def strength (b : Trial) (j : Bool) (r : ℝ) : ℝ :=
  if j then r / 16 else r / probeFactor b.index

def step (j : Bool) (r : ℝ) (l : Word) : Word := if j then .a r l else .b r l

theorem step_target (b : Trial) (j : Bool) (r : ℝ) (l : Word) :
    (step j r l).play (pair b) = (source b j).ideal (strength b j r) * l.play (pair b) := by
  cases j <;> rfl

variable (W : Built P h n b)

def command (j : Bool) (r : ℝ) : End :=
  tableKick P h n (values P h (if j then W.A else W.B)) (strength b j r)

def path : Word → End
  | .nil => 1
  | .a r l => command W true r * path l
  | .b r l => command W false r * path l

theorem step_path (j : Bool) (r : ℝ) (l : Word) :
    path W (step j r l) = command W j r * path W l := by cases j <;> rfl

theorem command_unitary (j : Bool) (r : ℝ) : command W j r ∈ unitary End :=
  table_unitary _ _ _ _ _

theorem path_unitary (l : Word) : path W l ∈ unitary End := by
  induction l with
  | nil => exact (unitary End).one_mem
  | a r l ih => exact (unitary End).mul_mem (command_unitary W true r) ih
  | b r l ih => exact (unitary End).mul_mem (command_unitary W false r) ih

theorem path_mem (l : Word) : path W l ∈ instruments := by
  induction l with
  | nil => exact instruments.one_mem
  | a r l ih | b r l ih => exact instruments.mul_mem (table_mem _ _ _ _ _) ih

#print axioms step_target
#print axioms step_path
#print axioms command_unitary
#print axioms path_unitary
#print axioms path_mem

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
