import Formal.ClockLateSignMaximum

/-!
Interchange the arms of the gate. The source has a self-loop, while the other arm takes d−1 steps to return.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.NearSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open LateSign (Space head start extra ket gate cycle mode triangle sample)

def step (n : ℕ) (a b : ℝ) :=
  gate none (head n) a b Complex.I * UnitaryAverage.relabel (LateSign.cycle n).symm

def orbit (n : ℕ) (a b : ℝ) := SignWindow.run (step n a b) (extra n)

def arm (n : ℕ) (a b : ℝ) := SignWindow.run (step n a b) (start n)

theorem valid (n : ℕ) (h : a^2+b^2=1) : BasisChange (step n a b) :=
  UnitaryAverage.compose (LateSign.unitary_gate (by simp [head]) h Complex.normSq_I)
    (UnitaryAverage.permutation (LateSign.cycle n).symm.injective)

theorem ready (n : ℕ) : dot (extra n) (extra n) = 1 := by
  simp [extra,LateSign.basis]

theorem source (n : ℕ) (h : a^2+b^2=1) : Orbit (orbit n a b) :=
  SignWindow.clock (valid n h) (ready n)

theorem action (n : ℕ) (a b : ℝ) (i : Space n) :
    step n a b *ᵥ ket i = LateSign.mode none (head n) a b Complex.I (LateSign.cycle n i) := by
  rw [step,← Matrix.mulVec_mulVec,LateSign.rotate,LateSign.column]

theorem path (a b : ℝ) (p : i ≤ n) :
    arm n a b i = ket (some ⟨i,by omega⟩) := by
  induction i with
  | zero => exact SignWindow.zero _ _
  | succ i ih =>
    unfold arm
    rw [SignWindow.next,← arm,ih (by omega),action]
    have q : LateSign.cycle n (some ⟨i,by omega⟩) = some ⟨i+1,by omega⟩ :=
      congrArg some (finRotate_of_lt (by omega : i < n))
    have e : (⟨i+1,by omega⟩ : Fin (n+1)) ≠ 0 := by simp [Fin.ext_iff]
    simp [q,LateSign.mode,head,e]

theorem end_arm (n : ℕ) (a b : ℝ) :
    arm n a b (n+1) = Complex.I • ((b:ℂ) • extra n - (a:ℂ) • start n) := by
  unfold arm
  rw [SignWindow.next,← arm,path _ _ le_rfl,action]
  have q : LateSign.cycle n (some ⟨n,by omega⟩) = head n := congrArg some finRotate_last
  simp [q,LateSign.mode,head,LateSign.start,extra]

end ClockNetwork.NearSign
