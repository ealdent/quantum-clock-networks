import LapseFirstKernel

/-! # The edge kernel is a cosine correlation at half-integer frequencies -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable (t : Turn) (x y : Point)

def uC (n : ℕ) := eval x (co t n)
def uS (n : ℕ) := eval x (si t n)

theorem norm_spin (n : ℕ) :
    uC t x n * uC t x n + uS t x n * uS t x n = 1 := by
  simpa only [map_add,map_mul,map_one,uC,uS] using congrArg (eval x) (circle t n)

def dot (n : ℕ) :=
  uC t x n * uC t y n + uS t x n * uS t y n

def det (n : ℕ) :=
  uC t x n * uS t y n - uS t x n * uC t y n

theorem spin_norm (n : ℕ) :
    dot t x y n * dot t x y n + det t x y n * det t x y n = 1 := by
  calc
    _ = (uC t x n * uC t x n + uS t x n * uS t x n) *
        (uC t y n * uC t y n + uS t y n * uS t y n) := by unfold dot det; ring
    _ = 1 := by rw [norm_spin,norm_spin,one_mul]

theorem spin_next (n : ℕ) :
    dot t x y (n+1) = dot t x y 1 * dot t x y n - det t x y 1 * det t x y n ∧
    det t x y (n+1) = det t x y 1 * dot t x y n + dot t x y 1 * det t x y n := by
  simp only [dot,det,uC,uS,co_step t n,si_step t n,show co t 1 = t.x by
    change t.x * 1 - t.y * 0 = _; ring,show si t 1 = t.y by
    change t.y * 1 + t.x * 0 = _; ring,map_add,map_sub,map_mul]
  constructor <;> ring

theorem spin_corr (n m : ℕ) :
    dot t x y (n+1) * dot t x y (m+1) + det t x y (n+1) * det t x y (m+1) =
      dot t x y n * dot t x y m + det t x y n * det t x y m := by
  rw [(spin_next t x y n).1,(spin_next t x y n).2,(spin_next t x y m).1,(spin_next t x y m).2]
  linear_combination (dot t x y n * dot t x y m + det t x y n * det t x y m) * spin_norm t x y 1

def edge (n : ℕ) :=
  (uC t x n + uC t x (n+1)) * (uC t y n + uC t y (n+1)) +
  (uS t x n + uS t x (n+1)) * (uS t y n + uS t y (n+1))

#print axioms norm_spin
#print axioms spin_norm
#print axioms spin_next
#print axioms spin_corr

end ADM.LapseShell.First
