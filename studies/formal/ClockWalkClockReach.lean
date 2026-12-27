import Formal.ClockWalkClockKernel

/-!
A connected zero-energy history cannot hide a conflicting route at a vertex of zero weight. Every slice is determined by the same scalar and the path operator.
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

def Zero (G : V → E → V → Prop) (r : V) (M : E → Mat Bit) :=
  ∃ ψ, ψ ≠ 0 ∧ energy G r M *ᵥ ψ = 0

omit [Fintype V] [Fintype E] in
theorem blank (h : slice ψ r 1 = 0) : slice ψ r = slice ψ r 0 • home := by
  funext i
  fin_cases i <;> simp [home,h]

theorem reached (h : energy G r M *ᵥ ψ = 0) (p : Walk G r x u) :
    slice ψ x = slice ψ r 0 • act M u home := by
  obtain ⟨b,w⟩ := kernel.mp h
  induction p with
  | start => exact blank b
  | step _ g ih => rw [w _ _ _ g,move,ih,Matrix.mulVec_smul,act]

theorem present (c : Connected G r) (h : energy G r M *ᵥ ψ = 0) (j : ψ ≠ 0) :
    slice ψ r 0 ≠ 0 := by
  intro e
  apply j
  funext ⟨x,i⟩
  obtain ⟨u,p⟩ := c x
  have a := reached h p
  rw [e,zero_smul] at a
  exact congrFun a i

theorem equivalent (c : Connected G r) : Zero G r M ↔ Fits G r (move M) home := by
  constructor
  · rintro ⟨ψ,j,h⟩
    have z := present c h j
    obtain ⟨a,b⟩ := kernel.mp h
    refine ⟨fun x => (slice ψ r 0)⁻¹ • slice ψ x,?_,fun x i y u => ?_⟩
    · dsimp only
      exact congrArg ((slice ψ r 0)⁻¹ • ·) (blank a) |>.trans (inv_smul_smul₀ z _)
    dsimp only
    rw [b _ _ _ u,move,move,Matrix.mulVec_smul]
  rintro ⟨s,a,b⟩
  refine ⟨fun k => s k.1 k.2,?_,kernel.mpr ⟨congrFun a 1,b⟩⟩
  intro h
  have m : s r 0 = 0 := congrFun h (r,0)
  rw [a] at m
  exact one_ne_zero m

theorem criterion (p : Probe M n) (c : Connected G r) :
    Zero G r M ↔ Consistent G r := (equivalent c).trans (fixed p c)

theorem all (p : Probe M n) (c : Connected G r) :
    Zero G r M ↔ Free G r := (equivalent c).trans (universal p c)

end ClockNetwork.WalkClock
