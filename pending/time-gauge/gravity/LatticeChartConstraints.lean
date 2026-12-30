import LatticeChartDomain

/-! # Exact Hamiltonian constraint and the sole unprojected spatial charges -/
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
open LatticeExact (Vacuum center strong_momentum)

theorem Complement.normal {A : Tensor R} (h : Complement A) : Normal A :=
  ⟨h.sym, fun _ _ _ ht r => h.cut _ (LatticeTT.tensor_sym _ ht.1 r)
    (LatticeTT.tensor_trace ht r) (LatticeTT.tensor_div ht r)⟩

theorem Complement.mean_zero {A : Tensor R} (h : Complement A) {S : Finset Site}
    (x : Coord S) (j : I) : avg (flux (field x) A j) = 0 := by
  rw [field,flux_coeff]
  simp only [synth,LatticeCharge.sectionField,map_sum,map_add,map_smul,
    LatticeCharge.partial_sine,LatticeCharge.partial_cosine,h.normal.section,smul_zero,
    zero_add,Finset.sum_const_zero]

variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

theorem Chart.base_energy (h : Inside s u.t d) :
    (g (u.core d)).energy (initial (u.core d) (Real.exp d.1*c) (u.P d) (u.sym d))
      (minimal (3*(Real.exp d.1*c)^2/16)) = 0 := by
  have e := sub_eq_zero.mp (u.scalar h)
  rw [initial_energy,sq (pair _ _)]
  change (g (u.core d)).w * kin (g (u.core d)).q (u.P d) (u.P d) -
      (Real.exp d.1*c/2:ℝ) • pair (g (u.core d)).q (u.P d) -
      (g (u.core d)).v * (g (u.core d)).ric = 0
  rw [e,smul_smul,show Real.exp d.1*c/2*((2/c)*Real.exp (-d.1))=1 by
    rw [Real.exp_neg]; field_simp [u.branch],one_smul]
  abel

theorem Chart.energy (h : Inside s u.t d) :
    (g (u.z d)).energy (u.W d) (minimal (3*c^2/16)) = 0 := by
  rw [Chart.W,Chart.z,scaled_energy,u.base_energy h,smul_zero]

theorem Chart.normal (h : Inside s u.t d) (N : R) :
    (g (u.z d)).H (u.W d) (minimal (3*c^2/16)) integral N = 0 := by
  rw [Metric.H,u.energy h,mul_zero,map_zero]

theorem Chart.flux (h : Inside s u.t d) (j : I) :
    LatticeLift.flux (u.q d) (u.P d) j = moment d j • (1:R) := by
  have hc := (smul_eq_zero.mp (u.vector h j)).resolve_left (by norm_num)
  have he := sub_eq_zero.mp hc
  have hv : avg (LatticeLift.flux (g (u.core d)).q (u.P d) j) =
      Real.exp (-(2*d.1)) * moment d j := by
    rw [u.metric h,flux_left,flux_flat (u.sym d),map_add,map_neg,map_add,LatticeChart.div_mean,
      add_zero,neg_zero,zero_add,Chart.P,flux_right,flux_scale_right,map_add,map_smul,
      (u.complement d).mean_zero,add_zero,smul_eq_mul]
    exact congrArg (_ * ·) (charge_mean _ _ _ _)
  change LatticeLift.flux (Real.exp (2*d.1) • (g (u.core d)).q) (u.P d) j = _
  rw [flux_scale_left,he,hv,smul_smul,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,
    one_mul]

theorem Chart.shift (h : Inside s u.t d) (X : Vec R) :
    (g (u.z d)).D (u.W d) integral X = ∑ j, avg (X j) * moment d j := by
  rw [Chart.W,initial_shift]
  change avg (dot X (LatticeLift.flux (u.q d) (u.P d))) = _
  simp only [dot,u.flux h,mul_smul_comm,mul_one,map_sum,map_smul,smul_eq_mul,mul_comm]

theorem Chart.vacuum_iff (h : Inside s u.t d) :
    Vacuum c (u.z d) (u.W d) ↔ moment d = 0 := by
  constructor
  · intro hv
    funext j
    have e := hv.shift (spike j 1)
    rw [u.shift h] at e
    simpa [spike,apply_ite,ite_mul,avg_one] using e
  intro hm
  have hd (X : Vec R) : (g (u.z d)).D (u.W d) integral X = 0 := by
    simp only [u.shift h,hm,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  exact ⟨(u.phi d).symm,rfl,rfl,rfl,rfl,u.energy h,strong_momentum _ _ rfl hd,u.normal h,hd⟩

#print axioms Chart.normal
#print axioms Chart.shift
#print axioms Chart.vacuum_iff
end ADM.Quantum.LatticeChart
