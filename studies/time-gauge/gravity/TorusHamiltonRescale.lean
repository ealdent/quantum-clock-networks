import TorusHamiltonEnergy
import TorusHamiltonFlat

/-! # Exact rescaling of the full velocity and the timelike Hamiltonian constraint -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open EinsteinKinetic (MatJet)
open LatticeShear (generator)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000


open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale)
open LatticeGauge (strain)
theorem motion_flat (r : ℝ) (N : R) (X : Vec R) (π : Tensor R) :
    motion (HJ.rescale (2*r) (flat 0)) N X π =
      size (2*r) • ((size (-r) * N) • normal π + strain X) := by
  have hw : (g (flat 0)).w = 1 := by simpa [HJ.origin_volume] using (g (flat 0)).volume
  have hs : size (-(3*r)) * size (2*r) = size (-r) := by rw [size_mul]; congr 1; ring
  have hb (v : R) : both (v • delta) π = v • v • π := by
    simp only [both_act,transpose_scale,sym_transpose delta_sym,scale_act,act_scale,
      act_delta,delta_act]
  simp only [motion,scaled_q,scaled_w,flat_q,hw,mul_one,hb,scale_pair,lie_size,normal,strain]
  funext i j
  apply eval_ext
  intro x
  have e := congrArg (eval x) hs
  rw [map_mul] at e
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,map_add,map_sub,map_mul,
    map_ofNat,show eval x (half R) = 1/2 from rfl]
  rw [← e]
  ring

#print axioms motion_flat

end ADM.Quantum.TorusModuli.Hamilton
