import Formal.ClockLateSignGate

/-!
Use a cycle of length n+1 and one extra mode. Only the return from the last position and the extra mode feed the two-mode gate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}

abbrev Space (n : ℕ) := Option (Fin (n+1))

def head (n : ℕ) : Space n := some 0
def start (n : ℕ) := ket (head n)
def extra (n : ℕ) := ket (X:=Space n) none

def cycle (n : ℕ) : Equiv.Perm (Space n) := Equiv.optionCongr (finRotate (n+1))

def step (n : ℕ) (a b : ℝ) (z : ℂ) :=
  gate (head n) none a b z * UnitaryAverage.relabel (cycle n).symm

def orbit (n : ℕ) (a b : ℝ) (z : ℂ) := run (step n a b z) (start n)

theorem size (n : ℕ) : Fintype.card (Space n) = n+2 := by
  simp [Space]

theorem valid (n : ℕ) (h : a^2+b^2=1) (k : Complex.normSq z = 1) :
    BasisChange (step n a b z) :=
  UnitaryAverage.compose (unitary_gate (by simp [head]) h k)
    (UnitaryAverage.permutation (cycle n).symm.injective)

theorem ready (n : ℕ) : dot (start n) (start n) = 1 := by
  simp [start,basis]

theorem source (n : ℕ) (h : a^2+b^2=1) (k : Complex.normSq z = 1) :
    Orbit (orbit n a b z) := SignWindow.clock (valid n h k) (ready _)

theorem rotate (p : Equiv.Perm X) (i : X) :
    UnitaryAverage.relabel p.symm *ᵥ ket i = ket (p i) := by
  funext j
  simp [Matrix.mulVec,dotProduct,UnitaryAverage.relabel,ket,Equiv.symm_apply_eq]

theorem action (n : ℕ) (a b : ℝ) (z : ℂ) (i : Space n) :
    step n a b z *ᵥ ket i = mode (head n) none a b z (cycle n i) := by
  rw [step,← Matrix.mulVec_mulVec,rotate,column]

theorem shift (a b : ℝ) (z : ℂ) (h : i < n) :
    step n a b z *ᵥ ket (some ⟨i,by omega⟩) = ket (some ⟨i+1,by omega⟩) := by
  rw [action]
  have q : cycle n (some ⟨i,by omega⟩) = some ⟨i+1,by omega⟩ :=
    congrArg some (finRotate_of_lt h)
  have e : (⟨i+1,by omega⟩ : Fin (n+1)) ≠ 0 := by simp [Fin.ext_iff]
  simp [q,mode,head,e]

theorem exit_step (n : ℕ) (a b : ℝ) (z : ℂ) :
    step n a b z *ᵥ extra n = z • ((b:ℂ) • start n - (a:ℂ) • extra n) := by
  rw [extra,action,show cycle n none = none from rfl]
  simp [mode,head,start]

end ClockNetwork.LateSign
