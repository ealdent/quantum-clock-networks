import TorusAtlasFields

/-! # Actual Hamiltonian and spatial constraints with all homogeneous shears -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open LatticeExact (Vacuum strong_momentum)
variable (u : Atlas s c)

theorem Atlas.base_energy (h : Ball s u.t d) :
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

theorem Atlas.energy (h : Ball s u.t d) :
    (g (u.z d)).energy (u.W d) (minimal (3*c^2/16)) = 0 := by
  rw [Atlas.W,Atlas.z,scaled_energy,u.base_energy h,smul_zero]

theorem Atlas.normal (h : Ball s u.t d) (N : R) :
    (g (u.z d)).H (u.W d) (minimal (3*c^2/16)) integral N = 0 := by
  rw [Metric.H,u.energy h,mul_zero,map_zero]

theorem Atlas.flux (h : Ball s u.t d) (j : I) :
    LatticeLift.flux (u.q d) (u.P d) j = u.charge d j • (1:R) := by
  have hc := (smul_eq_zero.mp (u.vector h j)).resolve_left (by norm_num)
  have he := sub_eq_zero.mp hc
  have hv : avg (LatticeLift.flux (g (u.core d)).q (u.P d) j) =
      Real.exp (-(2*d.1)) * u.charge d j := by
    rw [u.metric d,flux_left,flux_flat (u.sym d),map_add,map_neg,map_add,LatticeChart.div_mean,
      add_zero,neg_zero,zero_add,Atlas.P,flux_right,flux_scale_right,map_add,map_smul,
      (u.freeX d).zero_flux (u.complement d),add_zero,smul_eq_mul]
    rfl
  change LatticeLift.flux (Real.exp (2*d.1) • (g (u.core d)).q) (u.P d) j = _
  rw [flux_scale_left,he,hv,smul_smul,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,
    one_mul]

theorem Atlas.shift (h : Ball s u.t d) (X : Vec R) :
    (g (u.z d)).D (u.W d) integral X = ∑ j, avg (X j) * u.charge d j := by
  rw [Atlas.W,initial_shift]
  change avg (dot X (LatticeLift.flux (u.q d) (u.P d))) = _
  simp only [dot,u.flux h,mul_smul_comm,mul_one,map_sum,map_smul,smul_eq_mul,mul_comm]

theorem Atlas.vacuum_iff (h : Ball s u.t d) :
    Vacuum c (u.z d) (u.W d) ↔ u.charge d = 0 := by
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

#print axioms Atlas.normal
#print axioms Atlas.shift
#print axioms Atlas.vacuum_iff
end ADM.Quantum.TorusAtlas
