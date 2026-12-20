import Formal.ClockFreeClockFrame

/-!
Drop the boundary completely. The Hamiltonian sums only local squared deviations from edge transport. The memory can have any finite dimension.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FreeClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} [Fintype X] {M : E → Mat X} {T : V → Mat X}
variable {G : V → E → V → Prop}
open WalkClock

open scoped ComplexOrder MatrixOrder
variable [Fintype V] [Fintype E] {ψ : V × X → ℂ}

def atV (ψ : V × X → ℂ) (x : V) (i : X) := ψ (x,i)

def row (G : V → E → V → Prop) (M : E → Mat X) :
    Matrix (V × E × V × X) (V × X) ℂ
  | (x,i,y,a) => if G x i y then
      (fun p => if p = (y,a) then 1 else 0) -
      (fun p => if p.1 = x then M i a p.2 else 0) else 0

def H (G : V → E → V → Prop) (M : E → Mat X) : Mat (V × X) :=
  (row G M)ᴴ * row G M

theorem positive (G : V → E → V → Prop) (M : E → Mat X) : (H G M).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

theorem cost (G : V → E → V → Prop) (M : E → Mat X) (ψ : V × X → ℂ) :
    dot ψ (H G M *ᵥ ψ) = (ClockNetwork.weight (row G M *ᵥ ψ) : ℂ) := by
  rw [← dot_self,H]
  change star ψ ⬝ᵥ _ = star (_ *ᵥ ψ) ⬝ᵥ _
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]

theorem zero_cost :
    H G M *ᵥ ψ = 0 ↔ row G M *ᵥ ψ = 0 := by
  constructor
  · intro u
    have e := cost G M ψ
    rw [u,show dot ψ 0 = 0 by simp [dot],eq_comm,Complex.ofReal_eq_zero,weight_zero] at e
    exact e
  intro u
  rw [H,← Matrix.mulVec_mulVec,u,Matrix.mulVec_zero]

omit [Fintype E] in
theorem penalty (g : G x a y) (M : E → Mat X) (ψ : V × X → ℂ) (i : X) :
    (row G M *ᵥ ψ) (x,a,y,i) = atV ψ y i - (M a *ᵥ atV ψ x) i := by
  rw [Matrix.mulVec,row,if_pos g,sub_dotProduct]
  congr 1
  · simp [dotProduct,atV]
  simp [dotProduct,Fintype.sum_prod_type,Matrix.mulVec,atV]

theorem kernel :
    H G M *ᵥ ψ = 0 ↔ Section G (fun i z => M i *ᵥ z) (atV ψ) := by
  rw [zero_cost]
  constructor
  · intro h x i y w
    funext j
    exact sub_eq_zero.mp ((penalty w M ψ j).symm.trans (congrFun h _))
  intro s
  funext ⟨x,i,y,a⟩
  by_cases u : G x i y
  · rw [penalty u,s _ _ _ u,sub_self]
    rfl
  rw [Matrix.mulVec,row,if_neg u,zero_dotProduct]
  rfl

end ClockNetwork.FreeClock
