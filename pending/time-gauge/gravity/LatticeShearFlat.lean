import LatticeShearProbe

/-! # Purely kinetic inputs on the exact constraint surface -/
noncomputable section
namespace ADM.Quantum.LatticeShear
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open LatticeChart
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)


variable {p : Coord S} {θ : Tensor R}

theorem flat_z (h : Inside 0 u.t ((0,0,p) : Input S)) :
    u.z (0,0,p) = flat 0 := by
  simp only [LatticeChart.Chart.z,mul_zero,HJ.rescale_zero]
  apply Subtype.ext
  rw [← data_eq (u.core _),← data_eq (flat 0),u.metric h,u.phi,flat_q]
  change pack (delta + field (0 : Coord S),0) = pack (delta,0)
  rw [field_zero,add_zero]

theorem moment_zero (p : Coord S) : moment (0,0,p) = 0 := by
  funext i
  simp [moment_coord_sum]

theorem flat_vacuum (h : Inside 0 u.t ((0,0,p) : Input S)) :
    LatticeExact.Vacuum c (flat 0) (u.W (0,0,p)) := by
  rw [← flat_z u h]
  exact (u.vacuum_iff h).mpr (moment_zero p)

theorem flat_div (h : Inside 0 u.t ((0,0,p) : Input S)) :
    divT chart (u.P (0,0,p)) = 0 := by
  funext j
  have e := u.flux h j
  rw [LatticeChart.Chart.q,flat_z u h,flat_q,flux_flat (u.sym _),moment_zero,
    Pi.zero_apply,zero_smul,neg_eq_zero] at e
  apply eval_ext
  intro x
  have v := congrArg (eval x) e
  rw [map_add,map_zero] at v
  rw [Pi.zero_apply,map_zero]
  linarith

theorem flat_trace (h : Inside 0 u.t ((0,0,p) : Input S)) :
    (c/2:ℝ) • pair delta (u.P (0,0,p)) = kin delta (u.P (0,0,p)) (u.P (0,0,p)) := by
  have e := u.energy h
  have hw : (g (flat 0)).w = 1 := by simpa [HJ.origin_volume] using (g (flat 0)).volume
  rw [LatticeChart.Chart.W,flat_z u h,initial_energy,sq,hw,flat_q,one_mul,Metric.ric,
    HJ.origin_ricci,pair_zero,mul_zero,sub_zero,sub_eq_zero] at e
  exact e.symm

theorem flat_force (h : Inside 0 u.t ((0,0,p) : Input S)) (hθ : Probe θ)
    (N : R) (X : Vec R) :
    force c N X θ (u.P (0,0,p)) (u.sym _) = -avg (N * density c θ (u.P (0,0,p))) := by
  rw [force_eq c N X hθ.tt,hθ.flux_zero (u.sym _) (flat_div u h)]
  simp [dot]

theorem small_ray (p : Coord S) :
    ∀ᶠ t in 𝓝 (0:ℝ), Inside 0 u.t ((0,0,t • p) : Input S) := by
  simpa only [ray,smul_zero] using u.near.self_of_nhds.ray 0 p

theorem factor_P (p : Coord S) (t : ℝ) :
    u.P (0,0,t • p) = t • u.velocity 0 0 p t := by
  simpa only [ray,smul_zero] using u.factor_P u.near.self_of_nhds 0 p t

theorem velocity_zero (p : Coord S) : u.velocity 0 0 p 0 = field p := by
  simp [u.velocity_zero,dual]

#print axioms flat_vacuum
#print axioms flat_trace
#print axioms flat_force
end ADM.Quantum.LatticeShear
