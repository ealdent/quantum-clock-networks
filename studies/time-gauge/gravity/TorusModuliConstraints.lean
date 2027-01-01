import TorusModuliChart

/-! # Exact ADM constraints and the homogeneous part of the shifted momentum -/
noncomputable section
namespace ADM.Quantum.TorusModuli
open TorusSpace Wheeler Filter LatticeLift
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeReduced (scaled_energy scaled_vacuum)
open LatticeExact (Vacuum)
open LatticeShear (Probe)

variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

/-- The mean flux of the correction vanishes, but the unprojected equation
still carries exactly the three translation charges of the wave data. -/
theorem Chart.base_flux (h : Inside s u.t d) (j : I) :
    flux (g (u.core d)).q (u.P d) j = (Real.exp (-(2*d.1)) * moment d j) • (1:R) := by
  have e := sub_eq_zero.mp ((smul_eq_zero.mp (u.vector h j)).resolve_left (by norm_num))
  rw [e]
  congr 1
  rw [u.metric h,flux_left,flux_flat (u.sym d),map_add,map_neg,map_add,LatticeChart.div_mean,
    add_zero,neg_zero,zero_add,Chart.P,flux_right,flux_scale_right,map_add,map_smul,
    field_flux_cut (u.complement d),add_zero,smul_eq_mul,field_flux]
  rfl

theorem Chart.flux (h : Inside s u.t d) (j : I) :
    LatticeLift.flux (u.q d) (u.P d) j = moment d j • (1:R) := by
  change LatticeLift.flux (Real.exp (2*d.1) • (g (u.core d)).q) (u.P d) j = _
  rw [flux_scale_left,u.base_flux h,smul_smul,← mul_assoc,← Real.exp_add,add_neg_cancel,
    Real.exp_zero,one_mul]

theorem Chart.shift (h : Inside s u.t d) (X : Vec R) :
    (g (u.z d)).D (u.W d) integral X = ∑ j, avg (X j) * moment d j := by
  rw [Chart.W,initial_shift]
  change avg (dot X (LatticeLift.flux (u.q d) (u.P d))) = _
  simp only [dot,u.flux h,mul_smul_comm,mul_one,map_sum,map_smul,smul_eq_mul,mul_comm]

theorem Chart.base_energy (h : Inside s u.t d) :
    (g (u.core d)).energy (initial (u.core d) (Real.exp d.1*c) (u.P d) (u.sym d))
      (minimal (3*(Real.exp d.1*c)^2/16)) = 0 := by
  rw [initial_energy,sq (pair _ _)]
  change (g (u.core d)).w * kin (g (u.core d)).q (u.P d) (u.P d) -
      (Real.exp d.1*c/2:ℝ) • pair (g (u.core d)).q (u.P d) -
      (g (u.core d)).v * (g (u.core d)).ric = 0
  rw [sub_eq_zero.mp (u.scalar h),smul_smul,
    show Real.exp d.1*c/2*((2/c)*Real.exp (-d.1)) = 1 by rw [Real.exp_neg]; field_simp [u.branch],
    one_smul]
  abel

theorem Chart.energy (h : Inside s u.t d) :
    (g (u.z d)).energy (u.W d) (minimal (3*c^2/16)) = 0 := by
  rw [Chart.W,Chart.z,scaled_energy,u.base_energy h,smul_zero]

theorem Chart.vacuum_iff (h : Inside s u.t d) :
    Vacuum c (u.z d) (u.W d) ↔ moment d = 0 := by
  constructor
  · intro hv
    funext j
    have e := hv.shift (spike j 1)
    rw [u.shift h] at e
    simpa [spike,apply_ite,ite_mul,avg_one] using e
  intro hm
  apply scaled_vacuum (u.sym d) (u.phi d) (u.base_energy h)
  funext j
  rw [u.base_flux h,hm,Pi.zero_apply,mul_zero,zero_smul,Pi.zero_apply]

/-- All TT test directions annihilate the correction, including constants. -/
theorem Chart.cut (d : Input S) {A : Tensor R} (ha : Transverse A) :
    avg (pair A (u.Z d)) = 0 := (u.complement d).cut A ha.sym ha.trace ha.div

/-- The shear measured by a constant test is an actual momentum coordinate. -/
theorem Chart.probe_P (d : Input S) {θ : Tensor R} (hθ : Probe θ) :
    avg (pair θ (u.P d)) = Real.exp (-(2*d.1)) * ∑ i, project θ i * d.2.2.1 i := by
  rw [Chart.P,pair_add,pair_rate,map_add,map_smul,u.cut d hθ.tt,add_zero,smul_eq_mul,
    field,pair_add,map_add,hθ.field_zero,add_zero,← uniform_pair,uniform_project hθ]

theorem Chart.project_P (d : Input S) :
    project (u.P d) = Real.exp (-(2*d.1)) • d.2.2.1 := by
  funext i
  rw [project,basis,u.probe_P d (uniform_probe _),project_uniform]
  simp [Pi.single_apply]

#print axioms Chart.energy
#print axioms Chart.flux
#print axioms Chart.vacuum_iff
#print axioms Chart.probe_P
#print axioms Chart.project_P
end ADM.Quantum.TorusModuli
