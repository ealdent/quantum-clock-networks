import SplitCenterBase

/-! # The odd convolution carried by the centered translation -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset SplitADM
open SplitWick.Domain.Spatial (Translation)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ} {X : Vec R}

/-- Combine the opposite nearest neighbors for all three directions.
Coincident displacements on small grids are summed with multiplicity. -/
def centerWeight (X : Vec R) (n : ℕ) (y : Cell n) : ℝ :=
  ∑ k, avg (X k) * ((if y = rot n (arm k r1 n) then gain n else 0) -
    (if y = -rot n (arm k r1 n) then gain n else 0))

theorem center_odd (X : Vec R) (n : ℕ) (y : Cell n) :
    centerWeight X n (-y) = -centerWeight X n y := by
  rw [centerWeight,centerWeight,←Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  simp only [neg_eq_iff_eq_neg,neg_neg]
  rw [←mul_neg,neg_sub]

theorem center_sum (X : Vec R) (f : Cell n → ℝ) :
    ∑ y, centerWeight X n y * f y = ∑ k, avg (X k) * (gain n *
      (f (rot n (arm k r1 n)) - f (-rot n (arm k r1 n)))) := by
  simp only [centerWeight,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [←Finset.mul_sum]
  simp [sub_mul,ite_mul,sum_sub_distrib,mul_sub]

theorem read_center_dq (x : Raw n) (s : Cell n) (k i j : I) :
    read x s (dq r1 k i j) = gain n *
      ((axisBlock (s + rot n (arm k r1 n)) false i j).eval x -
       (axisBlock (s + -rot n (arm k r1 n)) false i j).eval x) := by
  have h : r1.h n = mesh n := by simp [r1, Radius.fixed, Radius.h]
  simp only [dq,symField,read_mul,read_half,read_add,read_diff,read_letter,
    axis_eval,rot_neg,h,gain]
  ring

theorem read_centered (h : Translation X) (x : Raw n) (s : Cell n) :
    read x s (centered X) = ∑ y, centerWeight X n y *
      (∑ i, ∑ j, (axisBlock s true i j).eval x * (axisBlock (s+y) false i j).eval x) := by
  have hev (k : I) : eval (node n s) (X k) = avg (X k) := by
    conv_lhs => rw [h k]
    rw [map_smul,map_one,smul_eq_mul,mul_one]
  have hp (i j : I) : read x s (p i j) = (axisBlock s true i j).eval x := by
    rw [read_p,axis_eval,momentumAt]
  simp only [centered,pairE,read_total,read_mul,read_coeff,hev,hp,read_center_dq,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [center_sum]
  apply sum_congr rfl
  intro k _
  ring

/-- Identity of symbols on arbitrary real raw field configurations. -/
theorem center_eval (h : Translation X) (x : Raw n) :
    (kernel (centerWeight X n)).eval x = (grid n (centered X)).eval x := by
  simp only [kernel,Block.eval_collect,Block.eval_scale,hop,Block.eval_prod,grid,eval_expand]
  change _ = (count n)⁻¹ * ∑ s, read x s (centered X)
  simp only [read_centered h,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun y _ => ?_
  simp only [mul_left_comm (centerWeight X n y) (count n)⁻¹]

#print axioms center_odd
#print axioms center_sum
#print axioms read_center_dq
#print axioms read_centered
#print axioms center_eval
end ADM.Split.Repeat
