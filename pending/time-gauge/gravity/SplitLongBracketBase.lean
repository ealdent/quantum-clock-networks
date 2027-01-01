import SplitAxialLift

/-! # Reducing the finite Poisson bracket to two coordinate velocities -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Axial Nonalias cosMode sinMode cosProfile)
open NodeShift (spatial DS)
open Three.BetaTest (movedSite)
variable {n : ℕ} {z : Raw n} {u v : R}

def qLine (z : Raw n) (h : Cell n → ℝ) (t : ℝ) : Raw n :=
  fun b => z b + t * (if b.2 = ((0,0),false) then h b.1 else 0)

theorem qVelocity (e : E) (z : Raw n) (h : Cell n → ℝ) :
    HasDerivAt (fun t => e.grid n (qLine z h t))
      (∑ x, coord (e.grid n) (x,(0,0),false) z * h x) 0 := by
  have he (t : ℝ) : fields (qLine z h t) = Expr.variation (fields z) ((0,0),false) h t := by
    funext i s
    by_cases h' : i = ((0,0),false) <;> simp [fields,qLine,Expr.variation,h']
  have hd := e.derivative (gridModel n) (grid_parts n) (fields z) ((0,0),false) h
  simp only [Expr.coord_eq,Expr.grid,he,mul_assoc,← mul_sum]
  exact hd

def sweep (z : Raw n) (B : E) (h : Cell n → ℝ) : ℝ :=
  ∑ x, coord (B.grid n) (x,(0,0),false) z * h x

theorem poisson_sweep {A B : E} {g h : Cell n → ℝ}
    (hA : ∀ s (a : Slot), count n * coord (A.grid n) (s,a,true) z =
      if a = (0,0) then g s else 0)
    (hB : ∀ s (a : Slot), count n * coord (B.grid n) (s,a,true) z =
      if a = (0,0) then h s else 0) :
    poisson (A.grid n) (B.grid n) z = sweep z A h - sweep z B g := by
  rw [poisson,sweep,sweep,←sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum,sum_eq_single_of_mem (0,0) (mem_univ _)]
  · rw [mul_sub,mul_left_comm (count n),hB,←mul_assoc (count n),hA,
      if_pos rfl,if_pos rfl,mul_comm (g s)]
  intro a _ ha
  rw [mul_sub,mul_left_comm (count n),hB,←mul_assoc (count n),hA,
    if_neg ha,if_neg ha,mul_zero,zero_mul,sub_zero]

#print axioms qVelocity
#print axioms poisson_sweep

end ADM.Split.AxialLie
