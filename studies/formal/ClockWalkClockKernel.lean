import Formal.ClockWalkClockPenalty

/-!
The full zero eigenspace imposes precisely the local edge equations and one blank boundary. Edges with no physical link carry zero penalty.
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

theorem cost (G : V → E → V → Prop) (r : V) (M : E → Mat Bit) (ψ : V × Bit → ℂ) :
    dot ψ (energy G r M *ᵥ ψ) = (ClockNetwork.weight (residual G r M *ᵥ ψ) : ℂ) := by
  rw [← dot_self,energy]
  change star ψ ⬝ᵥ _ = star (_ *ᵥ ψ) ⬝ᵥ _
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]

theorem null_space :
    energy G r M *ᵥ ψ = 0 ↔ residual G r M *ᵥ ψ = 0 := by
  constructor
  · intro u
    have e := cost G r M ψ
    rw [u,show dot ψ 0 = 0 by simp [dot],eq_comm,Complex.ofReal_eq_zero,weight_zero] at e
    exact e
  intro u
  rw [energy,← Matrix.mulVec_mulVec,u,Matrix.mulVec_zero]

theorem kernel :
    energy G r M *ᵥ ψ = 0 ↔ slice ψ r 1 = 0 ∧ Section G (move M) (slice ψ) := by
  rw [null_space]
  constructor
  · intro h
    refine ⟨(pin G r M ψ).symm.trans (congrFun h _),fun x i y w => ?_⟩
    funext j
    exact sub_eq_zero.mp ((edge w r M ψ j).symm.trans (congrFun h _))
  rintro ⟨h,s⟩
  funext j
  rcases j with _|⟨x,i,y,a⟩
  · exact (pin _ _ _ _).trans h
  by_cases u : G x i y
  · rw [edge u,s _ _ _ u,move,sub_self]
    rfl
  rw [Matrix.mulVec,residual,if_neg u,zero_dotProduct]
  rfl

end ClockNetwork.WalkClock
