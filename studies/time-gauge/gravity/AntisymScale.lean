import AntisymAlgebra

/-! # Exact metric scaling of the antisymmetric acceleration -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

theorem inverse_path (z : Q) (t : ℝ) :
    (g (path z t)).b = Real.exp (-4/3*t) • (g z).b := by
  have e : ADM.act (g z).b (g (path z t)).q = Real.exp (4/3*t) • (ADM.delta : Tensor R) := by
    rw [path_q,← (g z).inverse]
    funext i j
    simp only [ADM.act,Pi.smul_apply,mul_smul_comm,Finset.smul_sum]
  have h := act_assoc (g z).b (g (path z t)).q (g (path z t)).b
  rw [e,(g (path z t)).reverse,act_delta] at h
  rw [← h]
  calc
    _ = Real.exp (-4/3*t) • (Real.exp (4/3*t) • (g (path z t)).b) := by
      rw [smul_smul,← Real.exp_add,show -4/3*t+4/3*t=0 by ring,Real.exp_zero,one_smul]
    _ = _ := by
      congr 1
      conv => lhs; arg 2; rw [← delta_act (g (path z t)).b]
      funext i j
      simp only [ADM.act,Pi.smul_apply,smul_mul_assoc,Finset.smul_sum]

theorem w_path (z : Q) (t : ℝ) :
    (g (path z t)).w = Real.exp (-2*t) • (g z).w := by
  rw [← nu_sq,← nu_sq,path_nu,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul,
    ← Real.exp_add,show -t + -t = -2*t by ring,pow_two]

theorem actual_path (z : Q) (r s : R) (t : ℝ) :
    actual (path z t) r s = Real.exp (-10/3*t) • actual z r s := by
  funext i
  simp only [actual,w_path,Metric.metricShift,inverse_path,applyVec,
    Pi.smul_apply,smul_eq_mul,smul_mul_assoc,← Finset.smul_sum,mul_smul_comm,
    smul_smul,← Real.exp_add,show -4/3*t + -2*t = -10/3*t by ring]

theorem lie_path (z : Q) (r s f : R) (t : ℝ) :
    region.read (path z t) (lie (xi r s) f) =
      Real.exp (-10/3*t) • region.read z (lie (xi r s) f) := by
  rw [read_lie,read_lie,actual_path]
  simp only [HalfFock.transport,Electric.Chart.dir,Electric.Chart.div,
    Pi.smul_apply,Derivation.map_smul,smul_mul_assoc,← Finset.smul_sum,smul_add]
  rw [smul_comm (1/2:ℝ)]

theorem field_path (z : Q) (r s f : R) (t : ℝ) :
    region.read (path z t) (field (lie (xi r s) f)) =
      Real.exp (-10/3*t) • region.read z (field (lie (xi r s) f)) := by
  simp only [field,map_mul,read_scalar,mul_assoc,lie_path,smul_mul_assoc]
  exact congrArg (fun x => Real.exp (-10/3*t) • (region.read z (lie (xi r s) f) * x))
    (path_channel z t)

theorem position_path (t : ℝ) (r s f : R) :
    conj t (position (lie (xi r s) f)) =
      ex (-10/3*t) • position (lie (xi r s) f) := by
  rw [position,conj_mult]
  change mult _ = coeffOp (Real.exp (-10/3*t)) (field (lie (xi r s) f))
  rw [← coeff_mult]
  apply mult_by_value
  intro z
  rw [pull_value,HJ.value_smul]
  exact (congrArg avg (field_path z r s f t)).trans (map_smul avg _ _)

theorem conj_neg (t : ℝ) (A : Op) : conj t (-A) = -conj t A := by
  rw [← neg_one_smul ℂ A,conj_smul,neg_one_smul ℂ (conj t A)]

/-- The exponent is fixed by the density lapse, for every interaction. -/
theorem delta_scaled (t : ℝ) (u : Interaction) (Λ : ℝ) (r s f : R) :
    delta (scaled t u Λ) r s f = ex (-4/3*t) • (-position (lie (xi r s) f)) := by
  rw [delta_conj,delta_base,conj_neg,position_path,
    ← smul_neg (ex (-10/3*t)) (position (lie (xi r s) f)),smul_smul,
    ex_add,show 2*t + -10/3*t = -4/3*t by ring]

#print axioms inverse_path
#print axioms actual_path
#print axioms delta_scaled
end ADM.Quantum.Response.Antisym
