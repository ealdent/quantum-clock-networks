import Formal.ClockFreeClockEdges

/-!
Transport the entire memory at once. The tall matrix of vertex frames repeats the input norm squared once for each position.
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

def lift (T : V → Mat X) : Matrix (V × X) X ℂ := fun p i => T p.1 p.2 i

omit [Fintype E] [Fintype V] in
theorem value (T : V → Mat X) (z : X → ℂ) (x : V) :
    atV (lift T *ᵥ z) x = T x *ᵥ z := rfl

omit [Fintype E] in
theorem gram (t : Frame G M T) :
    (lift T)ᴴ * lift T = (Fintype.card V : ℂ) • (1 : Mat X) := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  change ∑ x : V, ((T x)ᴴ * T x) i j = _
  have e (x : V) : (T x)ᴴ * T x = 1 := t.isometry x
  simp [e]

theorem columns (t : Frame G M T) (z : X → ℂ) : H G M *ᵥ (lift T *ᵥ z) = 0 := by
  apply kernel.mpr
  intro x i y g
  rw [value,value,t.edge _ _ _ g,← Matrix.mulVec_mulVec]

theorem propagate (h : H G M *ᵥ ψ = 0) (a : Walk G r x u) :
    atV ψ x = productOf M u *ᵥ atV ψ r := by
  induction a with
  | start => rw [nil,Matrix.one_mulVec]
  | step _ g ih => rw [(kernel.mp h) _ _ _ g,ih,step,← Matrix.mulVec_mulVec]

theorem span (t : Frame G M T) (c : Connected G r) :
    H G M *ᵥ ψ = 0 ↔ ∃ z : X → ℂ, ψ = lift T *ᵥ z := by
  constructor
  · intro h
    refine ⟨(T r)ᴴ *ᵥ atV ψ r,?_⟩
    funext ⟨x,i⟩
    change atV ψ x i = atV (lift T *ᵥ _) x i
    obtain ⟨u,w⟩ := c x
    rw [value,Matrix.mulVec_mulVec,t.ratio w,← propagate h w]
  rintro ⟨z,rfl⟩
  exact columns t z

end ClockNetwork.FreeClock
