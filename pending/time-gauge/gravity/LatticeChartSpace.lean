import LatticeReducedForm
import LatticeChargeTranslation
import SplitTranslation

/-! # Canonical finite TT coordinates and projected ADM constraints -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)

abbrev Coord (S : Finset Site) := ↥S → Fin 2 → ℝ
abbrev Input (S : Finset Site) := ℝ × Coord S × Coord S

variable {S : Finset Site}

def extend (x : Coord S) : Data := by
  classical
  exact fun i => if h : (i.1, i.2.1) ∈ S then x ⟨(i.1,i.2.1),h⟩ i.2.2 else 0

theorem extend_at (x : Coord S) (i : Site) (hi : i ∈ S) (b : Fin 2) :
    extend x (idx i b) = x ⟨i,hi⟩ b := by
  simp [extend,idx,hi]

def orbit (u : Point) (x : Coord S) : Coord S :=
  fun i b => LatticeCharge.rotate u (extend x) (idx i.val b)

def action (u : Point) (d : Input S) : Input S := (d.1, orbit u d.2.1, orbit u d.2.2)

def moment (d : Input S) := charge S (extend d.2.1) (extend d.2.2)

/-- The shift by c dV has already been removed, and Z is the non-TT
correction to the physical momentum, with both indices raised. -/
def ham (c : ℝ) (d : Input S) (Z : Tensor R) :=
  c/2 * (coordinates S (extend d.2.2) (extend d.2.1) + Real.exp (2*d.1) * avg (diag Z))

def Cut (X : Tensor R) : Prop :=
  ∀ B : Tensor R, Sym B → pair delta B = 0 → divT chart B = 0 → avg (pair B X) = 0

def shifted (u : Point) (X : Tensor R) : Tensor R :=
  fun i j => TorusSpace.translate u (X i j)

def scalarEq (z : Q) (d : ℝ) (P : Tensor R) : R :=
  pair (g z).q P - d • ((g z).w * kin (g z).q P P - (g z).v * (g z).ric)

def vectorEq (z : Q) (P : Tensor R) (i : I) : R :=
  (-(1/2) : ℝ) • LatticeExact.center (flux (g z).q P i)

#print axioms extend_at
end ADM.Quantum.LatticeChart
