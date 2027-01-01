import ExpandingTrace
import Mathlib.Tactic.Module

/-! # Finite exponential dressing on a domain of differential operators -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

/-- Polynomial right commutation. No exponential growth or integrability
is assumed of a test wave. -/
def tilt (c : ℂ) (a : L) (A : Op) : Op :=
  A + c • br A (mult a) + (c^2/2) • br (br A (mult a)) (mult a)

variable (c : ℂ) (a : L) (A B : Op)

theorem tilt_add : tilt c a (A+B) = tilt c a A + tilt c a B := by
  simp only [tilt,left_add,smul_add]
  abel

theorem tilt_smul (x : ℂ) : tilt c a (x • A) = x • tilt c a A := by
  simp only [tilt,left_smul,smul_add,smul_comm c x,smul_comm (c^2/2) x]

theorem tilt_fix (e : br A (mult a) = 0) : tilt c a A = A := by
  rw [tilt,e,left_zero,smul_zero,smul_zero,add_zero,add_zero]

theorem tilt_mult (b : L) : tilt c a (mult b) = mult b :=
  tilt_fix _ _ _ (br_mult _ _)

theorem tilt_coeff (b : L) (x : ℝ) : tilt c a (coeffOp x b) = coeffOp x b :=
  tilt_fix _ _ _ (commute_coeff _ _ _)

theorem tilt_core {a : L} (ha : Geometry a) (κ : ℝ) (r : R) :
    tilt c a (core κ r) = core κ r := tilt_fix _ _ _ (core_preserves κ r ha)

def Twice (A : Op) := ∀ a b c, br (br (br A (mult a)) (mult b)) (mult c) = 0

theorem Twice.tilted {A : Op} (h : Twice A) : Twice (tilt c a A) := by
  intro b d e
  unfold Twice at h
  simp only [tilt,left_add,left_smul,h,smul_zero,add_zero]

theorem tilt_comp {A : Op} (h : Twice A) (b : L) (z : ℂ) :
    tilt z b (tilt c a A) =
    tilt c a A + z • br A (mult b) + (z*c) • br (br A (mult a)) (mult b) +
      (z^2/2) • br (br A (mult b)) (mult b) := by
  unfold Twice at h
  simp only [tilt,left_add,left_smul,h,smul_zero,add_zero,smul_add,smul_smul]
  abel

theorem tilt_comm {A : Op} (h : Twice A) (b : L) (z : ℂ) :
    tilt z b (tilt c a A) = tilt c a (tilt z b A) := by
  rw [tilt_comp c a h,tilt_comp z b h,tilt,tilt,
    swap_right A _ _ (br_mult a b),mul_comm z c]
  abel

#print axioms tilt_add
#print axioms tilt_smul
#print axioms tilt_fix
#print axioms Twice.tilted
#print axioms tilt_comp
#print axioms tilt_comm

end ADM.Quantum.Response
