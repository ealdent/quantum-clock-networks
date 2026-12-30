import EinsteinKineticMatrix

/-! Determinant of the cubic exponential path, estimated before
integration. The determinant and volume have zero first three changes
for a trace-free perturbation. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

theorem det_newton {S : Type} [CommRing S] (A : Tensor S) (z : S) :
    2 * det (delta + z • A) =
    2 + 2*z*diag A + z^2 * (diag A * diag A - diag (act A A)) +
      2*z^3*det A := by
  simp [det,delta,act,diag,Fin.sum_univ_three]
  ring

theorem det_traceless {S : Type} [CommRing S] (A : Tensor S) (ha : diag A = 0) :
    diag (act A (act A A)) = 3 * det A := by
  have e : A 2 2 = -(A 0 0 + A 1 1) := by
    simp only [diag,Fin.sum_univ_three] at ha
    exact eq_neg_of_add_eq_zero_right ha
  simp only [det,act,diag,Fin.sum_univ_three,e]
  ring

def lift (h : Tensor R) (t : ℝ) := curve (truncated h) t

@[simp] theorem lift_zero (h : Tensor R) : lift h 0 = flat 0 := curve_zero _

theorem metric_near {h : Tensor R} (hh : PhysicalTT h) :
    ∀ᶠ t in 𝓝 (0:ℝ), (g (lift h t)).q = delta + T t • truncated h t := by
  filter_upwards [(truncated_jet hh.symm hh.traceFree).admissible_near] with t ht
  change (unpack (curve (truncated h) t).val).1 = _
  rw [curve_eq ht,unpack_pack,metricPath,T_scale]

theorem b_jet {h : Tensor R} (hh : PhysicalTT h) :
    MatJet (fun t => (g (lift h t)).b) (-h) := (truncated_jet hh.symm hh.traceFree).inverse

theorem v_jet {h : Tensor R} (hh : PhysicalTT h) :
    JetVariation (fun t => (g (lift h t)).v) 0 := (truncated_jet hh.symm hh.traceFree).volume

theorem q_jet {h : Tensor R} (hh : PhysicalTT h) :
    MatJet (fun t => (g (lift h t)).q) h := by
  intro i j
  apply ((truncated_jet hh.symm hh.traceFree).metric_jet i j).congr
  filter_upwards [metric_near hh] with t ht
  rw [ht,metricPath,T_scale]

def tailMetric (h : Tensor R) (t : ℝ) := secondMetric h + t • thirdMetric h

def detTail (h : Tensor R) (t : ℝ) : R :=
  2 * diag (tailMetric h t) +
  (diag (truncated h t) * diag (truncated h t) - diag (act (truncated h t) (truncated h t))) +
  2 * (T t * det (truncated h t))

theorem det_factor {h : Tensor R} (hh : PhysicalTT h) :
    ∀ᶠ t in 𝓝 (0:ℝ), 2 * (det (g (lift h t)).q - 1) = T t ^ 2 * detTail h t := by
  filter_upwards [metric_near hh] with t ht
  have e : diag (truncated h t) = T t * diag (tailMetric h t) := by
    change diag (h + t • tailMetric h t) = _
    rw [trace_add,zero_trace hh,T_scale,trace_mul,zero_add]
  rw [ht,mul_sub,det_newton,detTail,e]
  ring

theorem secondMetric_eq (h : Tensor R) : secondMetric h = half R • act h h := T_scale _ _
theorem thirdMetric_eq (h : Tensor R) : thirdMetric h = sixth • act (act h h) h := T_scale _ _

@[simp] theorem truncated_zero (h : Tensor R) : truncated h 0 = h := by simp [truncated]
@[simp] theorem tailMetric_zero (h : Tensor R) : tailMetric h 0 = secondMetric h := by
  simp [tailMetric]

theorem detTail_zero {h : Tensor R} (hh : PhysicalTT h) : detTail h 0 = 0 := by
  rw [detTail,tailMetric_zero,truncated_zero,zero_trace hh,secondMetric_eq,trace_mul,T_zero]
  rw [← mul_assoc,half_spec]
  ring

theorem detTail_jet {h : Tensor R} (hh : PhysicalTT h) : JetVariation (detTail h) 0 := by
  have p : MatJet (truncated h) (secondMetric h) := (truncated_jet hh.symm hh.traceFree).velocity
  have q : MatJet (tailMetric h) (thirdMetric h) := fun _ _ => JetVariation.line _ _
  have d := det_jet (q := truncated h) p
  have e := (((JetVariation.const 2).mul q.trace).add
    ((p.trace.mul p.trace).sub (p.mul p).trace)).add ((JetVariation.const 2).mul (T_jet.mul d))
  simp only [truncated_zero,T_zero,zero_mul,zero_add,add_zero,zero_trace hh,mul_zero,
    one_mul,trace_add,secondMetric_eq,thirdMetric_eq,scale_act,act_scale,trace_mul,
    act_assoc,det_traceless h (zero_trace hh)] at e
  convert e using 1
  calc
    0 = ((6 * sixth) - 3 * (2 * half R) + 2) * det h := by rw [sixth_spec,half_spec]; ring
    _ = _ := by ring

#print axioms det_newton
#print axioms det_traceless
#print axioms det_factor
#print axioms detTail_jet
end ADM.Quantum.EinsteinKinetic
