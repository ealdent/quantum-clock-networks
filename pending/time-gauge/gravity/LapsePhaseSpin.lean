import LapseShell

/-! # A variable phase for testing an arbitrary pair of advances -/
noncomputable section
namespace ADM.LapseShell.Phase
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3400

structure Turn where
  x : R
  y : R
  unit : x*x+y*y = 1

variable (t : Turn)

def orbit : ℕ → R × R
  | 0 => (1,0)
  | n+1 => let v := orbit n; (t.x*v.1 - t.y*v.2,t.y*v.1 + t.x*v.2)

def co (n : ℕ) := (orbit t n).1
def si (n : ℕ) := (orbit t n).2

theorem co_step (n : ℕ) : co t (n+1) = t.x * co t n - t.y * si t n := rfl
theorem si_step (n : ℕ) : si t (n+1) = t.y * co t n + t.x * si t n := rfl

theorem co_back (n : ℕ) : t.x * co t (n+1) + t.y * si t (n+1) = co t n := by
  rw [co_step,si_step]
  conv_rhs => rw [← one_mul (co t n),← t.unit]
  ring

theorem si_back (n : ℕ) : t.x * si t (n+1) - t.y * co t (n+1) = si t n := by
  rw [co_step,si_step]
  conv_rhs => rw [← one_mul (si t n),← t.unit]
  ring

theorem circle (n : ℕ) : co t n * co t n + si t n * si t n = 1 := by
  induction n with
  | zero => change (1:R)*1+0*0 = 1; ring
  | succ n ih =>
    rw [co_step,si_step]
    calc
      _ = (co t n * co t n + si t n * si t n) * (t.x * t.x + t.y * t.y) := by ring
      _ = 1 := by rw [ih,t.unit,one_mul]

theorem next_zero (k : Index 1) (i : Fin 1) : next k i 0 = k 0 + 1 := by
  rw [Subsingleton.elim i 0,next,Pi.add_apply,Pi.single_eq_same]

def waves : Waves 1 R where
  c k := co t (k 0)
  s k := si t (k 0)
  C _ := t.x
  S₁ _ := t.y
  add_c k i := by rw [next_zero]; rfl
  add_s k i := by rw [next_zero]; rfl
  sub_c k i := by rw [next_zero,co_back]
  sub_s k i := by rw [next_zero,si_back]
  circle k := circle t (k 0)
#print axioms co_step
#print axioms si_step
#print axioms co_back
#print axioms si_back
#print axioms circle
#print axioms next_zero

end ADM.LapseShell.Phase
