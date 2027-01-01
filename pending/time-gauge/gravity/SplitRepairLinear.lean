import SplitRepairBase

/-! # Exact real linearity on raw lattice fields and on Wick operators -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick TorusSpace Finset
open SplitWick.Domain.Spatial (Translation)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat

variable {n : ℕ}

private theorem read_shift_linear (x : Raw n) (s : Cell n) (a : ℝ) (X Y : Vec R) :
    read x s (SplitADM.shift (a • X + Y)) =
      a * read x s (SplitADM.shift X) + read x s (SplitADM.shift Y) := by
  simp only [SplitADM.shift,pairE,read_total,read_mul,read_add,read_coeff,Pi.add_apply,
    Pi.smul_apply,map_add,Derivation.map_smul,map_smul,smul_eq_mul,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

private theorem read_center_linear (x : Raw n) (s : Cell n) (a : ℝ) (X Y : Vec R) :
    read x s (centered (a • X + Y)) =
      a * read x s (centered X) + read x s (centered Y) := by
  simp only [centered,pairE,read_total,read_mul,read_coeff,Pi.add_apply,
    Pi.smul_apply,map_add,map_smul,smul_eq_mul,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

theorem read_shiftFix (x : Raw n) (s : Cell n) (a : ℝ) (X Y : Vec R) :
    read x s (shiftFix (a • X + Y)) =
      a * read x s (shiftFix X) + read x s (shiftFix Y) := by
  have h : a • X + Y - meanShift (a • X + Y) =
      a • (X - meanShift X) + (Y - meanShift Y) := by
    rw [map_add,map_smul,smul_sub]
    abel
  simp only [shiftFix,read_add,h,read_shift_linear]
  rw [map_add,map_smul,read_center_linear]
  ring

private theorem grid_read (x : Raw n) (e : E) :
    (grid n e).eval x = (count n)⁻¹ * ∑ s, read x s e := by
  simp only [grid,Block.eval_scale,Block.eval_collect,eval_expand]
  rfl

theorem grid_shiftFix (x : Raw n) (a : ℝ) (X Y : Vec R) :
    (grid n (shiftFix (a • X + Y))).eval x =
      a * (grid n (shiftFix X)).eval x + (grid n (shiftFix Y)).eval x := by
  simp only [grid_read,read_shiftFix,sum_add_distrib,←mul_sum]
  ring

theorem grid_shiftFix_split (x : Raw n) (X : Vec R) :
    (grid n (shiftFix X)).eval x =
      ((grid n (SplitADM.shift (X - meanShift X))).plus
        (grid n (centered (meanShift X)))).eval x := by
  simp only [Block.eval_plus,grid_read,shiftFix,read_add,sum_add_distrib,mul_add]

theorem grid_shiftFix_translation {X : Vec R} (h : Translation X) (x : Raw n) :
    (grid n (shiftFix X)).eval x = (grid n (centered X)).eval x := by
  rw [grid_shiftFix_split,meanShift_eq h,sub_self,Block.eval_plus]
  have hz : (grid n (SplitADM.shift 0)).eval x = 0 := by
    simp [grid_read,SplitADM.shift,pairE,read_total,read_mul,read_add,read_coeff]
  rw [hz,zero_add]

theorem grid_shiftFix_mean_zero {X : Vec R} (h : ∀ i, avg (X i) = 0) (x : Raw n) :
    (grid n (shiftFix X)).eval x = (grid n (SplitADM.shift X)).eval x := by
  have hz : meanShift X = 0 := by funext i; simp [meanShift_apply,h]
  rw [grid_shiftFix_split,hz,sub_zero,Block.eval_plus]
  have he : (grid n (centered 0)).eval x = 0 := by
    simp [grid_read,centered,pairE,read_total,read_mul,read_coeff]
  rw [he,add_zero]

namespace W

theorem shiftFix_action (a : ℝ) (X Y : Vec R) (j : ℕ) :
    action (shiftFix (a • X + Y)) j =
      (a:ℂ) • action (shiftFix X) j + action (shiftFix Y) j := by
  rw [action,action,action,←Block.wick_scale,←Block.wick_plus]
  exact wick_ext _ fun x => by rw [grid_shiftFix,Block.eval_plus,Block.eval_scale]

theorem shiftFix_translation {X : Vec R} (h : Translation X) (j : ℕ) :
    action (shiftFix X) j = Repeat.transport (centerWeight X (index j)) :=
  (wick_ext _ (grid_shiftFix_translation h)).trans (center_action h j).symm

theorem shiftFix_mean_zero {X : Vec R} (h : ∀ i, avg (X i) = 0) (j : ℕ) :
    action (shiftFix X) j = action (SplitADM.shift X) j :=
  wick_ext _ (grid_shiftFix_mean_zero h)

private theorem fixed_zero (j : ℕ) : action (shiftFix 0) j = 0 := by
  have e := shiftFix_action 1 0 0 j
  rw [one_smul,add_zero,Complex.ofReal_one,one_smul] at e
  exact add_left_cancel ((add_zero _).trans e).symm

/-- A real linear family at each cutoff, before taking any limits. -/
def fixedAction (j : ℕ) : Vec R →ₗ[ℝ] End where
  toFun X := action (shiftFix X) j
  map_add' X Y := by
    simpa only [one_smul,Complex.ofReal_one] using shiftFix_action 1 X Y j
  map_smul' a X := by
    simpa only [add_zero,fixed_zero,Complex.coe_smul,RingHom.id_apply] using
      shiftFix_action a X 0 j

theorem fixedAction_apply (j : ℕ) (X : Vec R) :
    fixedAction j X = action (shiftFix X) j := rfl

theorem shiftFix_form (X : Vec R) :
    form (shiftFix X) = form (SplitADM.shift X) := by
  have he : target (shiftFix X) = target (SplitADM.shift X) := shiftFix_continuum X
  have hc := encodes (shiftFix X)
  rw [he] at hc
  exact hc.unique (encodes _)

end W
#print axioms read_shiftFix
#print axioms grid_shiftFix
#print axioms grid_shiftFix_split
#print axioms grid_shiftFix_translation
#print axioms grid_shiftFix_mean_zero
#print axioms W.shiftFix_action
#print axioms W.shiftFix_translation
#print axioms W.shiftFix_mean_zero
#print axioms W.fixedAction
#print axioms W.fixedAction_apply
#print axioms W.shiftFix_form
end ADM.Split
