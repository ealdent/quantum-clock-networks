import Formal.ClockFreeClockDimension

/-!
One fixed unpinned qubit tests the dimension criterion. Reading a single column of a scaled coherence identifies the reduced word even up to phase.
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
variable {F : E → D → D} {z : D} {M : E → Mat Bit} {n : ℕ}
variable {G : V → E → V → Prop}
open WalkClock

open scoped ComplexOrder MatrixOrder
variable [Fintype V] [Fintype E] {T : V → Mat Bit}

omit [Fintype E] in
theorem controls (p : Probe M n) : Controls M := by
  refine ⟨p.unitary,fun i => ?_⟩
  rw [p.involutive]
  congr!

theorem complete (p : Probe M n) (c : Connected G r) :
    size G M = 2 ↔ Consistent G r := by
  change size G M = Fintype.card Bit ↔ Consistent G r
  rw [maximum c]
  exact ⟨fun g => (WalkClock.fixed p c).mp (g home),fun h => sufficient c h _ _ (involution p)⟩

theorem detects (p : Probe M n) (c : Connected G r) :
    size G M = 2 ↔ Free G r :=
  (complete p c).trans ((WalkClock.fixed p c).symm.trans (WalkClock.universal p c))

def record (ρ : Mat (V × Bit)) (y x : V) : Mat Bit :=
  ray (relative ρ y x *ᵥ home)

theorem start_value {Y : Type} [Fintype Y] (z : Y → ℂ) : (1 : Mat Y) *ᵥ z = z :=
  Matrix.one_mulVec _

omit [Fintype E] in
theorem test_column (M : E → Mat Bit) (u : List E) :
    productOf M u *ᵥ home = act M u home := by
  induction u with
  | nil => rw [nil,start_value,act]
  | cons i w ih => rw [step,← Matrix.mulVec_mulVec,ih,act]

omit [Fintype E] in
theorem recorded (p : Probe M n) (t : Frame G M T) (a : Walk G x y u) :
    record (law T) y x = ray (act M (reduce u) home) := by
  rw [record,transport t a,← collapse (controls p),test_column]

omit [Fintype E] in
theorem labels (p : Probe M n) (t : Frame G M T) {J : V → E → V → Prop}
    {S : V → Mat Bit} (s : Frame J M S) {b c : V} (a : Walk G x y u) (w : Walk J b c v) :
    record (law T) y x = record (law S) c b ↔ reduce u = reduce v := by
  rw [recorded p t a,recorded p s w,WalkProbe.rays p (WalkClock.clean u) (WalkClock.clean v)]

end ClockNetwork.FreeClock
