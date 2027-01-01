import SplitSqueezeEighthData

/-! # A mixed value of the pure potential using only local data -/
noncomputable section
namespace ADM.Split.Squeeze.Eighth
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}
open scoped InnerProductSpace

open Conformal

theorem no_kinetic (x s : Cell n) (a b : ℝ) : read (data x a b) s kinetic = 0 := by
  have h (i j : I) : read (data x a b) s (p i j) = 0 := by
    simp [read_p,momentumAt,data,line,pulse,conformal]
  unfold kinetic
  simp only [pairE,read_mul,read_minus,read_total,h,zero_mul,mul_zero,sum_const_zero,sub_zero]

theorem on_data (x : Cell n) (a b : ℝ) :
    (grid n (normal 1)).eval (data x a b) = (grid n potential).eval (data x a b) := by
  simp only [grid,Block.eval_scale,Block.eval_collect,block_eval,normal,read_mul,read_coeff,
    read_add,no_kinetic,map_one,one_mul,zero_add]

theorem four_data (hn : 20 ≤ n) (x : Cell n) :
    (grid n potential).eval (data x 1 1) - (grid n potential).eval (data x 1 0) -
      (grid n potential).eval (data x 0 1) + (grid n potential).eval (data x 0 0) =
        3 / (8 * count n * mesh n ^ 2) := by
  have h := conformal_mixed_value hn 1 x _ (plateau x) (conformal_scale _ 0) 1 1
  have h₁ : plateau x (walk x 1) = 1 := if_pos (mem_ball.mpr (walk_in x 1 (by decide) (by decide)))
  have h₂ : plateau x (walk x 2) = 1 := if_pos (mem_ball.mpr (walk_in x 2 (by decide) (by decide)))
  have hz (u v : Raw n) : line u v 0 = u := funext fun i => by simp [line]
  rw [←on_data,←on_data,←on_data,←on_data]
  simp only [data,hz]
  rw [h,h₁,h₂,sample,map_one,sample,map_one]
  ring

#print axioms no_kinetic
#print axioms on_data
#print axioms four_data

end ADM.Split.Squeeze.Eighth
