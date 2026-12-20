import Formal.ClockWalkReturnsCriterion

/-!
The trichotomy is independent of the choice of detecting controls. An even obstruction removes both modes. An odd return without an even obstruction leaves just one.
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


theorem parity (h : Consistent G r) : ¬ OddReturn G r := by
  rintro ⟨u,w,a⟩
  have f (_ : E) : Function.Involutive (fun z : ℤ => -z) := neg_neg
  have power (v : List E) :
      WalkClock.read (fun (_ : E) (z : ℤ) => -z) 1 v = (-1 : ℤ)^v.length := by
    induction v with
    | nil => simp [WalkClock.read]
    | cons i v ih => simp [WalkClock.read,ih,pow_succ]
  have b := WalkClock.action (F:=fun (_ : E) (z : ℤ) => -z) f 1 u
  rw [h w .start,power,power,a.neg_one_pow] at b
  norm_num [reduce] at b

variable [Fintype V] [Fintype E]

theorem zero_modes (p : Probe M n) (s : Undirected G) (c : Connected G r) :
    size G M = 0 ↔ ¬ EvenClosed G r := by
  rw [FreeClock.size,Submodule.finrank_eq_zero,Submodule.eq_bot_iff,← criterion p s c]
  exact ⟨fun a ⟨ψ,j,h⟩ => j (a ψ h),fun b ψ h => Classical.byContradiction fun j => b ⟨ψ,j,h⟩⟩

theorem two (p : Probe M n) (s : Undirected G) (c : Connected G r) :
    size G M = 2 ↔ EvenClosed G r ∧ ¬ OddReturn G r := by
  constructor
  · intro a
    exact ⟨by by_contra b; have := (zero_modes p s c).mpr b; omega,
      parity ((FreeClock.complete p c).mp a)⟩
  rintro ⟨h,j⟩
  exact (FreeClock.complete p c).mpr ((WalkClock.fixed p c).mp
    (solution p s c (no_odd p h j home)))

theorem single (p : Probe M n) (s : Undirected G) (c : Connected G r) :
    size G M = 1 ↔ EvenClosed G r ∧ OddReturn G r := by
  have a := zero_modes p s c
  have b := two p s c
  have h : size G M ≤ 2 := FreeClock.bound c
  by_cases d : EvenClosed G r <;> by_cases e : OddReturn G r <;> simp [d,e] at a b ⊢ <;> omega

end ClockNetwork.WalkReturns
