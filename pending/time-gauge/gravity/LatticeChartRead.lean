import LatticeChartFields

/-! # Decoding the chart from the actual metric and momentum -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

def scaleOf (z : Q) : ℝ := Real.log (eval 0 (pair delta (g z).q)/3) / 2

def extract (S : Finset Site) (A : Tensor R) : Coord S :=
  fun i b => pairing (packT A) (TensorForm.vector (idx i.val b))

/-- A single decoder on the ambient field data. It does not use a choice
of Fourier records, branch radius, chart center or nonlinear iteration. -/
def decode (S : Finset Site) (c : ℝ) (z : Q) (π : Tensor R) : Input S :=
  (scaleOf z,
    extract S (Real.exp (-(2*scaleOf z)) • (g z).q - delta),
    Real.exp (2*scaleOf z) • extract S (π - c • (volumeCovector z 1).1))

theorem extract_field (x : Coord S) : extract S (field x) = x := by
  funext i b
  rw [extract,field,metric_pack,LatticeCharge.probe S _ i.property,extend_at _ _ i.property]

theorem Chart.scale_of (hd : Inside s u.t d) : scaleOf (u.z d) = d.1 := by
  change Real.log (eval 0 (pair delta (u.q d))/3) / 2 = d.1
  rw [u.physical_metric hd,pair_rate,pair_add,(field_trig _).trace,delta_trace,add_zero,
    map_smul,map_ofNat,smul_eq_mul,mul_div_cancel_right₀ _ (by norm_num),Real.log_exp]
  ring

theorem Chart.extract_P (d : Input S) :
    extract S (u.P d) = Real.exp (-(2*d.1)) • d.2.2 := by
  funext i b
  rw [extract,Chart.P,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,(u.complement d).normal.section,add_zero]
  exact congrArg (Real.exp (-(2*d.1)) • ·)
    (congrFun (congrFun (extract_field d.2.2) i) b)

theorem Chart.decode_data (hd : Inside s u.t d) :
    decode S c (u.z d) (u.W d).P = d := by
  have hp : (u.W d).P - c • (volumeCovector (u.z d) 1).1 = u.P d := add_sub_cancel_left _ _
  have hq : (g (u.z d)).q = Real.exp (2*d.1) • (delta + field d.2.1) := u.physical_metric hd
  rw [decode,u.scale_of hd,hp,hq,u.extract_P,smul_smul,smul_smul,← Real.exp_add,← Real.exp_add,
    neg_add_cancel,add_neg_cancel,Real.exp_zero,one_smul,one_smul,add_sub_cancel_left,extract_field]

theorem Chart.injective :
    Set.InjOn (fun d => (u.z d,(u.W d).P)) {d | Inside s u.t d} := by
  intro d hd e he h
  rw [← u.decode_data hd,← u.decode_data he,(Prod.mk.inj h).1,(Prod.mk.inj h).2]

#print axioms Chart.decode_data
#print axioms Chart.injective
end ADM.Quantum.LatticeChart
