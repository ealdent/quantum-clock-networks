import SplitTransverseShift
import SplitShiftFlow

/-! # Separated spatial profiles and periodic finite differences -/
noncomputable section
namespace ADM.Split.CrossTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat EvenNode TransverseShift
open Dispersion (Axial)
open AxialData
open ShiftFlow (vary)
variable {n : ℕ} {u v : R} {a f w : Cell n → ℝ}

def Across (w : Cell n → ℝ) := ∀ x y : Cell n, x 1 = y 1 → w x = w y
def Still (n : ℕ) (k : Offset) := rot n k 1 = 0
abbrev T (n : ℕ) (k : Offset) := SplitLimit.shift n k
abbrev D (n : ℕ) := gridDiff n 1 r1

theorem still_eight (n : ℕ) : Still n (eight.steps n) := by
  simp [Still,eight,Near.fixed,rot]

theorem still_neg {k : Offset} (hk : Still n k) : Still n (-k) := by
  simp [Still,rot_neg,show rot n k 1 = 0 from hk]

theorem shifted {k : Offset} (hk : Still n k) (hw : Across w) : T n k w = w := by
  funext x
  exact hw (x + rot n k) x (by simp [show rot n k 1 = 0 from hk])

theorem axial_shift (hf : Axial f) (k : Offset) : Axial (T n k f) := by
  intro x y e
  exact hf (x + rot n k) (y + rot n k) (by simp [e])

theorem across_shift (hw : Across w) (k : Offset) : Across (T n k w) := by
  intro x y e
  exact hw (x + rot n k) (y + rot n k) (by simp [e])

theorem across_diff (hw : Across w) : Across (D n w) := by
  intro x y e
  simp only [D, gridDiff, LinearMap.smul_apply, LinearMap.sub_apply, Pi.smul_apply,
    Pi.sub_apply,show ∀ k, SplitLimit.shift n k w x = SplitLimit.shift n k w y from
      fun k => across_shift hw k x y e]

theorem other (hw : Across w) {i : I} (hi : i ≠ 1) : gridDiff n i r1 w = 0 := by
  have hs : Still n (arm i r1 n) := by simp [Still,rot,arm,hi]
  rw [gridDiff,LinearMap.smul_apply,LinearMap.sub_apply, shifted hs hw, shifted (still_neg hs) hw,
    sub_self,smul_zero]

theorem times (hf : Axial f) {i : I} (hi : i ≠ 0) (w : Cell n → ℝ) :
    gridDiff n i r1 (f*w) = f * gridDiff n i r1 w := by
  have move (k : Offset) (h : rot n k 0 = 0) :
      SplitLimit.shift n k (f*w) = f * SplitLimit.shift n k w := by
    funext x
    exact congrArg (· * w (x + rot n k)) (hf (x + rot n k) x (by simp [h]))
  have h : rot n (arm i r1 n) 0 = 0 := by simp [rot,arm,hi]
  rw [gridDiff,LinearMap.smul_apply,LinearMap.sub_apply,move _ h,
    move _ (by rw [rot_neg]; simp [h]),← mul_sub,LinearMap.smul_apply,LinearMap.sub_apply,mul_smul_comm]

theorem axial_mul {g : Cell n → ℝ} (hf : Axial f) (hg : Axial g) : Axial (f*g) := by
  intro x y e
  rw [Pi.mul_apply,Pi.mul_apply,hf x y e,hg x y e]

theorem move_mul (k : Offset) (f w : Cell n → ℝ) :
    T n k (f*w) = T n k f * T n k w := rfl

#print axioms still_eight
#print axioms still_neg
#print axioms shifted
#print axioms axial_shift
#print axioms across_diff
#print axioms other
#print axioms times
#print axioms axial_mul
#print axioms move_mul

end ADM.Split.CrossTest
