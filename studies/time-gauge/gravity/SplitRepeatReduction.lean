import SplitRepeatCell

/-! # Trace response of the full normal including curvature -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (scale frame Frequency side)
variable {n : ℕ}

/-- The same-site quadratic momentum polynomial selected by the trace test. -/
def averageFlat (n : ℕ) : Chart n Slot :=
  (Block.collect univ (flatBlock (n:=n))).scale (count n)⁻¹

theorem top_normal (x : Raw n) (s : Cell n) :
    Top x s (normal 1) 8 (flat (momentumAt x s)) := by
  have c : Top x s (.coeff 1) 0 1 := by
    change Lead (fun _ => TorusSpace.eval (node n s) 1) 0 1
    simp only [map_one]
    exact Lead.const 1
  simpa only [add_zero,one_mul] using c.mul ((top_kinetic x s).add (top_potential x s))

theorem normal_leading (x : Raw n) :
    Lead (fun t => (grid n (normal 1)).eval (line x (diagStep n) t)) 8
      ((averageFlat n).eval x) := by
  simp only [averageFlat,grid,Block.eval_scale,Block.eval_collect,eval_expand,eval_flatBlock]
  exact Lead.scale _ (Lead.sum _ (fun s _ => top_normal x s))

theorem trace_eight (j : ℕ) :
    (act shiftTrace)^[8] (W.action (normal 1) j) =
      (Nat.factorial 8:ℂ) • (averageFlat (W.index j)).wick (W.system (W.index j) Slot) :=
  (trace_system j).leading normal_leading

theorem act_iter {A : Type} [Ring A] [Algebra ℂ A] {Z X : A} (h : act Z X = 0) (m : ℕ) (Y : A) :
    (act Z)^[m] (act X Y) = act X ((act Z)^[m] Y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,act_swap h,Function.iterate_succ_apply']

#print axioms top_normal
#print axioms normal_leading
#print axioms trace_eight
#print axioms act_iter

end ADM.Split.Repeat
