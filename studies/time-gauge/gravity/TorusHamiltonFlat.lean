import TorusHamiltonIdentity

/-! # Physical momentum on a spatially flat slice at arbitrary log scale -/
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

open EinsteinKinetic (T)
variable {r : ℝ} {p : Coord S}

theorem core_flat (hd : Inside s u.t ((r,0,p) : Input S)) :
    u.core (r,0,p) = flat 0 := by
  apply Subtype.ext
  rw [← data_eq (u.core _),← data_eq (flat 0),u.metric hd,u.phi,flat_q]
  simp

theorem restored (r : ℝ) (p : Coord S) :
    (u.W (r,0,p)).P = (initial (u.core (r,0,p)) (Real.exp r * c) (u.P (r,0,p)) (u.sym _)).P := by
  simp only [Chart.W,Chart.z,initial,scale_volume_gradient,smul_smul,mul_comm c]

theorem flat_constraint (hd : Inside s u.t ((r,0,p) : Input S)) :
    kin delta (u.W (r,0,p)).P (u.W (r,0,p)).P =
      T (-(3/8)*(Real.exp r*c)^2) := by
  have e := u.base_energy hd
  rw [restored]
  rw [core_flat u hd] at e ⊢
  have hw : (g (flat 0)).w = 1 := by simpa [HJ.origin_volume] using (g (flat 0)).volume
  have hn : (g (flat 0)).normGrad (initial (flat 0) (Real.exp r*c) (u.P (r,0,p)) (u.sym _)) = 0 := by
    simp [Metric.normGrad,initial,outer,grad,pair]
  rw [Metric.energy,hn] at e
  simp only [Metric.kinetic,Metric.tau,hw,HJ.origin_volume,
    flat_q,Metric.ric,HJ.origin_ricci,pair_zero,minimal,initial,one_mul,
    add_zero,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0)] at e
  apply eval_ext
  intro x
  have ex := congrArg (eval x) e
  simp only [kin,initial,T,map_sub,map_add,map_mul,map_pow,map_zero,map_ofNat,
    constR,half,AlgHom.commutes,show ∀ y : ℝ, (algebraMap ℝ ℝ) y = y from fun _ => rfl] at ex ⊢
  linear_combination ex
#print axioms restored
#print axioms flat_constraint

end ADM.Quantum.TorusModuli.Hamilton
