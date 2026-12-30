import TorusHelixFlow

/-! # A nonzero initial wave velocity with the sign fixed by the branch -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

open LatticeLift (pair_rate)
open TorusMetric (drift bend normal)

def kick (s p : ℝ) : Params := (s,0,(0,p))
def amplitude (y : Params) : ℝ := y.2.1.2
def velocity (u : Atlas s c) (y : Params) : ℝ := amplitude (rhs u y)

theorem kick_origin (s : ℝ) : kick s 0 = origin s := rfl
theorem amplitude_kick (s p : ℝ) : amplitude (kick s p) = 0 := rfl

theorem kick_continuous (s c : ℝ) : Continuous (fun r => kick s (-c*r)) := by
  unfold kick; fun_prop

theorem transverse_mean : pair (frame oscillation) delta = 0 := by
  rw [frame_oscillation,pair_comm,screw_trace]
  apply eval_ext; intro p; simp

variable {p r : ℝ}

theorem kick_metric (hd : Ball s u.t (lift (kick s p))) :
    (g (u.core (lift (kick s p)))).q = delta := by
  rw [metric0 hd]
  simpa only [kick,Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero,add_zero] using screw_delta

theorem kick_weight (hd : Ball s u.t (lift (kick s p))) :
    (g (u.core (lift (kick s p)))).w = 1 := by
  apply eval_ext; intro x
  rw [inverse_density ((kick_metric hd).trans screw_delta.symm),map_one]
  norm_num

theorem kick_momentum (hd : Ball s u.t (lift (kick s p)))
    (hr : |r| ≤ 2*u.M) (he : traceEquation c (kick s p) r = 0) :
    pair (frame oscillation) (u.P (lift (kick s p))) =
      constField (2*(Real.exp (-(2*s))*p)) := by
  rw [Atlas.P,solve_trace hd hr he]
  change pair _ (Real.exp (-(2*(kick s p).1)) • _ + _) = _
  rw [corrected hd,frame_oscillation,screw_pair]
  simp [kick]

theorem kick_velocity (b : Gauge u) (hc : Prepared u (kick s p))
    (hr : |r| ≤ 2*u.M) (he : traceEquation c (kick s p) r = 0) :
    velocity u (kick s p) =
      2 * eval 0 (b.N (lift (kick s p))) * Real.exp (-(3*s)) * p := by
  let d := lift (kick s p)
  have hx : u.X d = 0 := by
    rw [u.X_eq hc.ball]
    change frame (put 0) = 0
    rw [map_zero,map_zero]
  have hx' : lie chart (0 : Vec R) (delta : Tensor R) = 0 := by funext i j; simp [lie]
  have hs : Scalar (pair (frame oscillation) (b.speed d)) := by
    rw [frame_oscillation]
    exact (screw_shape ..).pair (hc.speed b)
  have hmean : avg (pair (frame oscillation) (b.speed d)) =
      eval 0 (pair (frame oscillation) (b.speed d)) := by
    obtain ⟨r,hr⟩ := hs
    rw [hr,mean_const,eval_constField]
  change u.velocity d oscillation / 2 = _
  rw [← b.velocity hc.ball,hmean,Gauge.speed,residual,(hc.lapse_shift b).2,hx,add_zero,hx',
    add_zero,pair_sub,pair_mul,pair_add,pair_rate,transverse_mean,smul_zero,zero_add,pair_rate,
    transverse_mean,smul_zero,sub_zero,drift,bend,kick_weight hc.ball,one_smul,TorusMetric.normal,
    kick_metric hc.ball,delta_both,pair_rate,pair_sub,pair_mul,transverse_mean,mul_zero,sub_zero,
    pair_rate,kick_momentum hc.ball hr he,map_mul,map_smul,map_smul,eval_constField]
  change eval 0 (b.N d) * (Real.exp (-s) * (2 * (2*(Real.exp (-(2*s))*p)))) / 2 =
    2 * eval 0 (b.N d) * Real.exp (-(3*s)) * p
  rw [show -(3*s) = -s + -(2*s) by ring,Real.exp_add]
  ring

#print axioms kick_velocity

end ADM.Quantum.TorusAtlas.Helix
