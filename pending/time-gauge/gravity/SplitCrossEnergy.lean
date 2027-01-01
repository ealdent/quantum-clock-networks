import SplitCrossMoment

/-! # A weighted gradient square measures the remaining spatial bracket -/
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

theorem dual {k : Offset} (h : Still n k) (hw : Across w) (f g : Cell n → ℝ) :
    moment (f * T n k g) w = moment (T n (-k) f * g) w := by
  have he : (f * T n k g) * (D n w * D n w) =
      (f * (D n w * D n w)) * T n k g := by ring
  rw [moment,he,mean_shift,move_mul,move_mul,shifted (still_neg h) (across_diff hw),moment]
  apply congrArg (mean n)
  ring

theorem equal_cross {k : Offset} (h : Still n k) (hw : Across w) (f : Cell n → ℝ) :
    moment (f * T n (-k) f) w = moment (f * T n k f) w := by
  rw [dual h hw, mul_comm (T n (-k) f)]

theorem equal_square {k : Offset} (h : Still n k) (hw : Across w) (f : Cell n → ℝ) :
    moment (T n k f * T n k f) w = moment (f*f) w := by
  have hi : T n (-k) (T n k f) = f := by
    funext x
    change f (x + rot n (-k) + rot n k) = f x
    rw [rot_neg,add_assoc,neg_add_cancel,add_zero]
  rw [dual h hw,hi]

def energy (k : Offset) (f w : Cell n → ℝ) :=
  mean n (fun x => (f x - T n k f x)^2 * (D n w x)^2)

theorem energy_eq {k : Offset} (h : Still n k) (hw : Across w) (f : Cell n → ℝ) :
    energy k f w = 2 * moment (f*f) w - 2 * moment (f*T n k f) w := by
  have hi : (fun x => (f x - T n k f x)^2 * (D n w x)^2) =
      f*f*(D n w*D n w) + (T n k f*T n k f)*(D n w*D n w) -
      (2:ℝ) • ((f*T n k f)*(D n w*D n w)) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [energy,hi,map_sub,map_add,map_smul,smul_eq_mul,←moment,←moment,←moment,
    equal_square h hw]
  ring

theorem energy_pos {k : Offset} (he : ∃ x, f x ≠ T n k f x ∧ D n w x ≠ 0) :
    0 < energy k f w := by
  obtain ⟨x,hx,hd⟩ := he
  rw [energy,mean_eq]
  exact mul_pos (inv_pos.mpr (count_pos _)) (sum_pos'
    (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ⟨x,mem_univ _,mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_pos_of_ne_zero hd)⟩)

#print axioms dual
#print axioms equal_cross
#print axioms equal_square
#print axioms energy_eq
#print axioms energy_pos

end ADM.Split.CrossTest
