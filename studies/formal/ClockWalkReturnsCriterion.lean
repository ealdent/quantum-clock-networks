import Formal.ClockWalkReturnsLifting

/-!
A nonzero stationary qubit is compatible with the unpinned constraints exactly when all even-length returns cancel. Odd returns can then impose just one shared ray.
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


def EvenClosed (G : V → E → V → Prop) (r : V) :=
  ∀ ⦃u⦄, Walk G r r u → Even u.length → reduce u = []

def OddReturn (G : V → E → V → Prop) (r : V) :=
  ∃ u, Walk G r r u ∧ Odd u.length

theorem even_necessary (p : Probe M n) (j : z₀ ≠ 0) (h : Invariant G M r z₀) :
    EvenClosed G r :=
  fun _ a e => (empty_iff p).mp (restores p e j (h a))

theorem common (p : Probe M n) (h : EvenClosed G r) (a : Walk G r r u)
    (e : Odd u.length) (j : productOf M u *ᵥ z₀ = z₀) : Invariant G M r z₀ := by
  intro v b
  rcases Nat.even_or_odd v.length with f | f
  · exact trivial p (h b f) _
  have g := h (joinWalk a b) (by rw [List.length_append]; exact f.add_odd e)
  have w := trivial p g z₀
  rw [FreeClock.append,← Matrix.mulVec_mulVec,j] at w
  exact w

theorem no_odd (p : Probe M n) (h : EvenClosed G r) (a : ¬ OddReturn G r) (z : Qubit) :
    Invariant G M r z := by
  intro u w
  exact trivial p (h w ((Nat.even_or_odd _).resolve_right (fun e => a ⟨_,w,e⟩))) z

theorem suffices_even (p : Probe M n) (h : EvenClosed G r) :
    ∃ z : Qubit, z ≠ 0 ∧ Invariant G M r z := by
  by_cases a : OddReturn G r
  · obtain ⟨u,w,e⟩ := a
    have b := h (joinWalk w w) (by rw [List.length_append]; exact e.add_odd e)
    obtain ⟨z,j,d⟩ := odd_fixed p e b
    exact ⟨z,j,common p h w e d⟩
  exact ⟨home,fun b => one_ne_zero (congrFun b 0),no_odd p h a _⟩

variable [Fintype V] [Fintype E]

theorem criterion (p : Probe M n) (s : Undirected G) (c : Connected G r) :
    (∃ ψ, ψ ≠ 0 ∧ H G M *ᵥ ψ = 0) ↔ EvenClosed G r := by
  rw [exists_iff p s c]
  exact ⟨fun ⟨_,j,h⟩ => even_necessary p j h,suffices_even p⟩

end ClockNetwork.WalkReturns
