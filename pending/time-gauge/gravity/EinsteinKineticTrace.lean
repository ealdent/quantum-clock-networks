import EinsteinKineticVelocity

/-! The velocity commutator and its cyclic trace cancellations.
No simultaneous diagonalization of h and k is assumed. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

theorem three_sixths : 3 * sixth = half R := by
  have e := congrArg (algebraMap ℝ R) (show (3:ℝ) * (1/6) = 1/2 by norm_num)
  rw [map_mul,map_ofNat] at e
  exact e

theorem correction_at_zero (h k : Tensor R) :
    correction h k 0 = secondChange h k - act h k := by
  rw [correction,lift_zero,HJ.origin_inverse,delta_act,changeTail,T_zero,zero_smul,
    add_zero,truncated_zero]

theorem commutator (h k : Tensor R) :
    correction h k 0 = half R • (act k h - act h k) := by
  rw [correction_at_zero,secondChange]
  funext i j
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  calc
    _ = half R * (act k h i j - act h k i j) + (2 * half R - 1) * act h k i j := by ring
    _ = _ := by rw [half_spec]; ring

theorem trace_correction (h k : Tensor R) : diag (correction h k 0) = 0 := by
  rw [commutator,trace_mul,trace_sub,trace_cycle k h,sub_self,mul_zero]

theorem trace_orthogonal (h k : Tensor R) : diag (act k (correction h k 0)) = 0 := by
  rw [commutator,act_scale,act_sub,trace_mul,trace_sub,trace_rotate k k h,sub_self,mul_zero]

theorem trace_orthogonal' (h k : Tensor R) : diag (act h (correction h k 0)) = 0 := by
  rw [commutator,act_scale,act_sub,trace_mul,trace_sub,trace_rotate h h k,sub_self,mul_zero]

def next (h k : Tensor R) :=
  -act h (correction h k 0) + (thirdChange h k - act (secondMetric h) k)

theorem correction_jet {h : Tensor R} (hh : PhysicalTT h) (k : Tensor R) :
    MatJet (correction h k) (next h k) := by
  have p : MatJet (truncated h) (secondMetric h) := (truncated_jet hh.symm hh.traceFree).velocity
  have u : MatJet (changeTail h k) (thirdChange h k) := by
    simpa only [changeTail,zero_add] using
      (MatJet.const (secondChange h k)).add (MatJet.const (thirdChange h k)).time
  have d := (b_jet hh).mul (u.sub (p.mul (MatJet.const k)))
  simp only [changeTail,lift_zero,HJ.origin_inverse,delta_act,T_zero,zero_smul,
    add_zero,truncated_zero,act_zero,neg_act] at d
  rw [next,correction_at_zero]
  exact d

theorem trace_next (h k : Tensor R) : diag (next h k) = 0 := by
  rw [next,trace_add,trace_neg,trace_orthogonal',neg_zero,zero_add,trace_sub,thirdChange,
    trace_mul,trace_add,add_act,trace_add,secondMetric_eq,scale_act,trace_mul]
  simp only [act_assoc]
  rw [trace_rotate h k h,trace_rotate k h h]
  calc
    _ = (3 * sixth - half R) * diag (act h (act h k)) := by ring
    _ = 0 := by rw [three_sixths,sub_self,zero_mul]

/-- Controlled derivative of the trace of the normalized velocity. -/
theorem trace_jet {h : Tensor R} (hh : PhysicalTT h) (k : Tensor R) :
    JetVariation (fun t => diag (correction h k t)) 0 := by
  rw [← trace_next h k]
  exact (correction_jet hh k).trace

/-- The pure kinetic norm has no cubic term, already before averaging. -/
theorem norm_jet {h : Tensor R} (hh : PhysicalTT h) (k : Tensor R) :
    JetVariation (fun t => diag (act (k + T t • correction h k t)
      (k + T t • correction h k t))) 0 := by
  have e := (MatJet.const k).add (correction_jet hh k).time
  simpa only [zero_add,T_zero,zero_smul,add_zero,trace_add,
    trace_cycle (correction h k 0) k,trace_orthogonal] using (e.mul e).trace

#print axioms commutator
#print axioms trace_jet
#print axioms norm_jet
end ADM.Quantum.EinsteinKinetic
