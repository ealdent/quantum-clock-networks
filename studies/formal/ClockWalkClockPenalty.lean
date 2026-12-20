import Formal.ClockWalkClockTest

/-!
A rectangular residual matrix gives the physical positive semidefinite Hamiltonian. One row pins the ray of the memory at the anchor. Each oriented instance of an edge contributes two rows.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} {M : E → Mat Bit} {n : ℕ}
variable {G : V → E → V → Prop}
open scoped ComplexOrder MatrixOrder
variable [Fintype V] [Fintype E] {ψ : V × Bit → ℂ}

abbrev Row (V E : Type) := Option (V × E × V × Bit)

def slice (ψ : V × Bit → ℂ) (x : V) (i : Bit) := ψ (x,i)

def point (v : V × Bit) (p : V × Bit) : ℂ := if p=v then 1 else 0

def send (M : E → Mat Bit) (x : V) (e : E) (i : Bit) (p : V × Bit) : ℂ :=
  if p.1=x then M e i p.2 else 0

def residual (G : V → E → V → Prop) (r : V) (M : E → Mat Bit) :
    Matrix (Row V E) (V × Bit) ℂ
  | none => point (r,1)
  | some (x,e,y,i) => if G x e y then point (y,i) - send M x e i else 0

def energy (G : V → E → V → Prop) (r : V) (M : E → Mat Bit) : Mat (V × Bit) :=
  (residual G r M)ᴴ * residual G r M

theorem positive (G : V → E → V → Prop) (r : V) (M : E → Mat Bit) :
    (energy G r M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _

omit [Fintype E] in
theorem sample (v : V × Bit) (ψ : V × Bit → ℂ) : point v ⬝ᵥ ψ = ψ v := by
  simp [point,dotProduct]

omit [Fintype E] in
theorem source (M : E → Mat Bit) (x : V) (e : E) (i : Bit) (ψ : V × Bit → ℂ) :
    send M x e i ⬝ᵥ ψ = (M e *ᵥ slice ψ x) i := by
  simp [send,dotProduct,Fintype.sum_prod_type,Matrix.mulVec,slice]

omit [Fintype E] in
theorem pin (G : V → E → V → Prop) (r : V) (M : E → Mat Bit) (ψ : V × Bit → ℂ) :
    (residual G r M *ᵥ ψ) none = slice ψ r 1 := sample _ _

omit [Fintype E] in
theorem edge (g : G x a y) (r : V) (M : E → Mat Bit) (ψ : V × Bit → ℂ) (i : Bit) :
    (residual G r M *ᵥ ψ) (some (x,a,y,i)) = slice ψ y i - (M a *ᵥ slice ψ x) i := by
  rw [Matrix.mulVec,residual,if_pos g,sub_dotProduct,sample,source]
  rfl

end ClockNetwork.WalkClock
