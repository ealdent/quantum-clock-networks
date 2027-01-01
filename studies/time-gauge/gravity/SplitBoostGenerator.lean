import SplitBoostContinuous
import SplitADMGeometry

/-! # The infinitesimal action is the flat ADM shift from lapses 1 and cos x₀ -/
noncomputable section
namespace ADM.Split.Finite.GNS.Boost
open Real TorusSpace VolumeLaw Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3000


theorem u_rate : HasDerivAt u (1/2) 0 := by
  convert ((hasDerivAt_exp 0).sub_const 1).div ((hasDerivAt_exp 0).add_const 1)
    (by norm_num : exp 0 + 1 ≠ 0) using 1
  norm_num

theorem angle_rate (x : ℝ) : HasDerivAt (fun t => angle (u t) 0 x) (-sin x) 0 := by
  have h : HasDerivAt (fun t => tilt (u t) x) ((1/2)*sin x) 0 := by
    convert (u_rate.mul_const (sin x)).div ((u_rate.mul_const (cos x)).const_add 1)
      (lower_pos (valid 0) x).ne' using 1
    simp [u_zero]
  simp only [angle,zero_add,sub_zero,boost]
  convert (h.arctan.const_mul 2).const_sub x using 1
  simp [tilt,u_zero]

theorem move_rate (x : Point) :
    HasDerivAt (fun t => move (u t) 0 x) (-sin (x 0) • axis 0) 0 := by
  rw [hasDerivAt_pi]
  intro i
  by_cases hi : i = 0
  · subst i
    simpa [axis] using angle_rate (x 0)
  simpa [move,axis,hi,Ne.symm hi] using hasDerivAt_const (0:ℝ) (x i)

theorem σ_rate (f : R) (x : Point) :
    HasDerivAt (fun t => eval x ((coords t).σ f)) (-sin (x 0) * eval x (chart.d 0 f)) 0 := by
  have h := ((smooth f).differentiable (by simp) (move (u 0) 0 x)).hasFDerivAt.comp_hasDerivAt
    0 (move_rate x)
  rw [u_zero,move_zero,map_smul,smul_eq_mul] at h
  exact h

theorem b_rate (x : Point) : HasDerivAt (fun t => eval x (coords t).b) (cos (x 0)) 0 := by
  simp only [b_eval,B]
  simpa using (hasDerivAt_cosh 0).add ((hasDerivAt_sinh 0).mul_const (cos (x 0)))

/-- The same shift as the one produced by the ADM field-dependent bracket at q = I. -/
def X : Vec R := SplitADM.beta chart delta 1 (cs 0)

theorem X_eval : X = ![-sn 0,0,0] := by
  funext i
  fin_cases i <;>
    simp [X,SplitADM.beta,Metric.wedge,det,cof,delta,applyVec,grad,d_cs]

theorem X_rate (f : R) :
    SplitADM.lapseRate X f = -sn 0 * chart.d 0 f + 5 * cs 0 * f := by
  simp [SplitADM.lapseRate,X_eval,Electric.Chart.dir,Electric.Chart.div,
    Fin.sum_univ_three,d_sn]
  ring

theorem lapse_rate (f : R) (x : Point) :
    HasDerivAt (fun t => eval x ((coords t).lapse f)) (eval x (SplitADM.lapseRate X f)) 0 := by
  simp only [Coordinates.lapse,map_mul,map_pow]
  convert ((b_rate x).pow 5).mul (σ_rate f x) using 1
  simp only [Pi.pow_apply,X_rate,b_zero,σ_zero,map_mul,map_add,map_neg,map_ofNat,map_one,cs_eval,sn_eval]
  ring

/-- The autonomous lapse equation at every rapidity. -/
theorem lapse_rate_at (r : ℝ) (f : R) (x : Point) :
    HasDerivAt (fun t => eval x ((coords t).lapse f))
      (eval x (SplitADM.lapseRate X ((coords r).lapse f))) r := by
  have h : HasDerivAt (fun t => eval x ((coords t).lapse ((coords r).lapse f)))
      (eval x (SplitADM.lapseRate X ((coords r).lapse f))) (r-r) := by
    rw [sub_self]
    exact lapse_rate _ _
  simpa only [Function.comp_def,←lapse_add,sub_add_cancel,mul_one] using
    h.comp (h := fun s => s-r) r ((hasDerivAt_id' r).sub_const r)

#print axioms lapse_rate_at
#print axioms u_rate
#print axioms angle_rate
#print axioms move_rate
#print axioms σ_rate
#print axioms b_rate
#print axioms X
#print axioms X_eval
#print axioms X_rate
#print axioms lapse_rate

end ADM.Split.Finite.GNS.Boost
