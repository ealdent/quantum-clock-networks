import TorusHamiltonRescale

/-! # An exact identity for every lapse and shift solving the flat metric equation -/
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

variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

open Response (metricRate)
open EinsteinKinetic (T size size_cancel T_scale avg_T)
open LatticeGauge (strain normSq square)
variable {r : ℝ} {p : Coord S} {w : Input S} {N : R} {X : Vec R}

theorem normal_energy (hd : Inside s u.t ((r,0,p) : Input S)) (N : R) :
    dewitt ((size (-r) * N) • normal (u.W (r,0,p)).P) =
      T (-(3/2)*c^2) * N^2 := by
  rw [dewitt_scale,norm_normal,flat_constraint u hd]
  apply eval_ext
  intro x
  simp only [size,map_mul,map_ofNat,map_pow,show ∀ t : ℝ, eval x (T t) = t from fun _ => rfl,
    Real.exp_neg]
  field_simp
  ring

theorem match_flat (hd : Inside s u.t ((r,0,p) : Input S))
    (hm : metricRate u (r,0,p) N X = u.tangent (r,0,p) w) :
    (size (-r)*N) • normal (u.W (r,0,p)).P =
      field w.2.1 + (2*w.1:ℝ) • delta - strain X := by
  have he : u.z (r,0,p) = HJ.rescale (2*r) (flat 0) := by
    rw [Chart.z,core_flat u hd]
  change both (g (u.z (r,0,p))).q
    (N • (g (u.z (r,0,p))).velocity (u.W (r,0,p)) (minimal (3*c^2/16))) +
      lie chart X (g (u.z (r,0,p))).q = _ at hm
  rw [← motion_eq,he,motion_flat,Chart.tangent,u.physical_metric hd,field_zero,add_zero] at hm
  have h : size (2*r) • ((size (-r)*N) • normal (u.W (r,0,p)).P + strain X) =
      size (2*r) • (field w.2.1 + (2*w.1:ℝ) • delta) := by
    rw [hm,smul_add]
    simp only [size,← T_scale,smul_comm (2*w.1:ℝ) (Real.exp (2*r))]
  apply eq_sub_iff_add_eq.mpr
  simpa only [← mul_smul,size_cancel,one_smul] using
    congrArg (fun A : Tensor R => size (-(2*r)) • A) h

#print axioms normal_energy
#print axioms match_flat

end ADM.Quantum.TorusModuli.Hamilton
