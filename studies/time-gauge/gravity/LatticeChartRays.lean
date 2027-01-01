import LatticeChartTangent

/-! # The cubic kinetic coefficient of the joint solution -/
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
open scoped ContDiff
open Contact
open ShapeTime (joint)
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {s c r : ℝ} (u : Chart S s c)


theorem Chart.factor_P (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) (t : ℝ) :
    u.P (ray r x p t) = t • u.velocity r x p t := by
  by_cases ht : t = 0
  · rw [ht,ray_zero,u.zero_P h,zero_smul]
  funext i j
  rw [Pi.smul_apply,Pi.smul_apply,Chart.velocity,slopeT,secant,if_neg ht,ray_zero,
    u.zero_P h,Pi.zero_apply,Pi.zero_apply,sub_zero,smul_smul,mul_inv_cancel₀ ht,one_smul]

theorem Chart.flat_component (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) (t : ℝ) :
    avg (pair (dual r (field p)) (u.velocity r x p t)) =
      avg (pair (dual r (field p)) (dual r (field p))) := by
  by_cases ht : t = 0
  · rw [ht,u.velocity_zero]
  have hk : Transverse (dual r (field p)) := (field_trig p).scale _
  have eq := u.test_ray r x p hk.sym hk.trace hk.div t
  rw [u.factor_P h,pair_rate,map_smul,smul_eq_mul] at eq
  exact mul_left_cancel₀ ht eq

theorem Chart.kinetic_jet (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    HasDerivAt (kineticFactor (field x) (u.velocity r x p))
      (kineticCubic (field x) (dual r (field p))) 0 := by
  obtain ⟨B,hB⟩ := (u.ray_jets h x p).2
  let k := dual r (field p)
  have hd := (pair_jet (MatJet.const k) hB).base.average
  rw [zero_pair,zero_add] at hd
  have h0 := hd.unique ((hasDerivAt_const (0:ℝ) (avg (pair k k))).congr_of_eventuallyEq
    (Eventually.of_forall (u.flat_component h x p)))
  have hk : Transverse k := (field_trig p).scale _
  change avg (pair (dual r (field p)) B) = 0 at h0
  simpa only [h0,mul_zero,add_zero] using
    kinetic_differential (field_trig x) (u.velocity_zero r x p) hk.trace hB

theorem Chart.rescaled {d : Input S} (hd : Inside s u.t d) :
    u.H d = Real.exp d.1 * reducedEnergy (u.core d) (u.P d) := by
  have he := u.energy hd
  rw [Chart.W,initial_energy,sub_right_comm] at he
  have e := congrArg avg (sub_eq_zero.mp he)
  rw [map_sub,map_smul,smul_eq_mul,pair_comm (g (u.z d)).q (u.P d)] at e
  rw [sq] at e
  have eq : reducedEnergy (u.z d) (u.P d) = (c/2) * avg (pair (u.P d) (g (u.z d)).q) := by
    rw [reducedEnergy,EinsteinVertex.action,kin,pair_comm (g (u.z d)).q (u.P d)]
    exact e
  rw [Chart.z,reducedEnergy_scale _ _ _ (u.sym d)] at eq
  rw [u.coefficient hd,eq,Chart.scaleMomentum,HJ.Flow.hubble]
  change -( -c/4) * (2 * avg (pair (u.P d) (u.q d))) = c/2 * avg (pair (u.P d) (u.q d))
  ring

#print axioms Chart.rescaled
#print axioms Chart.kinetic_jet
end ADM.Quantum.LatticeChart
