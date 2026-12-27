import Formal.ClockWalkReturnsOdd

/-!
On an undirected connected graph the admissible values at one vertex are exactly the common fixed vectors of all products around closed walks.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkReturns
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} {M : E → Mat Bit} {n : ℕ}
variable {G : V → E → V → Prop}
open WalkClock

open FreeClock
variable {z₀ : Qubit}


def Invariant (G : V → E → V → Prop) (M : E → Mat Bit) (r : V) (z : Qubit) :=
  ∀ ⦃u⦄, Walk G r r u → productOf M u *ᵥ z = z

theorem agree (p : Probe M n) (s : Undirected G) (h : Invariant G M r z₀)
    (a : Walk G r x u) (b : Walk G r x v) : productOf M u *ᵥ z₀ = productOf M v *ᵥ z₀ := by
  have e := h (joinWalk a (turn s b))
  rw [FreeClock.append,reversal (controls p),← Matrix.mulVec_mulVec] at e
  have j := congrArg ((productOf M v) *ᵥ ·) e
  dsimp only at j
  rw [Matrix.mulVec_mulVec,inverse (sends (controls p) v),start_value] at j
  exact j

theorem solution (p : Probe M n) (s : Undirected G) (c : Connected G r)
    (h : Invariant G M r z₀) : Fits G r (move M) z₀ := by
  choose words w using c
  refine ⟨fun x => productOf M (words x) *ᵥ z₀,h (w r),fun x i y g => ?_⟩
  have e := agree p s h (w y) ((w x).step g)
  rw [FreeClock.step,← Matrix.mulVec_mulVec] at e
  exact e

variable [Fintype V] [Fintype E] {ψ : V × Bit → ℂ}

theorem necessary (h : H G M *ᵥ ψ = 0) : Invariant G M r (atV ψ r) :=
  fun _ a => (propagate h a).symm

theorem nonzero (c : Connected G r) (h : H G M *ᵥ ψ = 0) (j : ψ ≠ 0) : atV ψ r ≠ 0 := by
  intro e
  apply j
  funext ⟨x,i⟩
  obtain ⟨u,a⟩ := c x
  change atV ψ x i = 0
  rw [propagate h a,e,Matrix.mulVec_zero]
  rfl

theorem exists_iff (p : Probe M n) (s : Undirected G) (c : Connected G r) :
    (∃ ψ, ψ ≠ 0 ∧ H G M *ᵥ ψ = 0) ↔ ∃ z : Qubit, z ≠ 0 ∧ Invariant G M r z := by
  constructor
  · rintro ⟨ψ,j,h⟩
    exact ⟨_,nonzero c h j,necessary h⟩
  rintro ⟨z,j,h⟩
  obtain ⟨f,e,w⟩ := solution p s c h
  refine ⟨fun q => f q.1 q.2,fun b => j ?_,FreeClock.kernel.mpr w⟩
  exact e.symm.trans (congrArg (fun φ => atV φ r) b)

end ClockNetwork.WalkReturns
