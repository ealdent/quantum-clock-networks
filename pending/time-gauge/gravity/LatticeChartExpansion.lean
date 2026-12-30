import LatticeChartRays
import LatticeReducedSpectrum

/-! # The second and third Taylor coefficients of one common analytic Hamiltonian -/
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


def Chart.factor (r : ℝ) (x p : Coord S) (t : ℝ) :=
  Real.exp r * (kineticFactor (field x) (u.velocity r x p) t - curvatureFactor (field x) t)

theorem Chart.factorization (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    ∀ᶠ t in 𝓝 (0:ℝ), u.H (ray r x p t) = t^2 * u.factor r x p t := by
  filter_upwards [h.ray x p,u.ray_core h x p,curvature_factor (field_trig x).sym]
    with t ht he hq
  rw [u.rescaled ht,he,reducedEnergy,hq,u.factor_P h,Chart.factor]
  change Real.exp r * (avg (inv (field x) t * kin _ _ _) - _) = _
  rw [kin_scale_left,kin_scale_right,smul_smul,← sq,mul_smul_comm,map_smul,smul_eq_mul,
    kineticFactor]
  ring

theorem Chart.factor_zero (r : ℝ) (x p : Coord S) :
    u.factor r x p 0 = quadratic r (field x) (field p) := by
  have ht : pair delta (dual r (field p)) = 0 := by
    rw [dual,pair_rate,(field_trig p).trace,smul_zero]
  rw [Chart.factor,curvature_zero,kinetic_start _ (u.velocity_zero _ _ _) ht]
  rfl

theorem Chart.factor_derivative (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    HasDerivAt (u.factor r x p) (cubic r (field x) (field p)) 0 :=
  ((u.kinetic_jet h x p).sub (curvature_derivative (field_trig x))).const_mul (Real.exp r)

theorem Chart.quadratic_limit (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    Tendsto (fun t => u.H (ray r x p t) / t^2) (𝓝[≠] 0)
      (𝓝 (quadratic r (field x) (field p))) := by
  rw [← u.factor_zero]
  refine ((u.factor_derivative h x p).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (u.factorization h x p)]
    with t ht he
  change t ≠ 0 at ht
  rw [he]
  field_simp

theorem Chart.cubic_limit (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    Tendsto (fun t => (u.H (ray r x p t) - t^2 * quadratic r (field x) (field p)) / t^3)
      (𝓝[≠] 0) (𝓝 (cubic r (field x) (field p))) := by
  refine (hasDerivAt_iff_tendsto_slope.mp (u.factor_derivative h x p)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (u.factorization h x p)]
    with t ht he
  change t ≠ 0 at ht
  rw [slope_def_field,sub_zero,u.factor_zero,he]
  field_simp

theorem Chart.deSitter_limit {τ : ℝ}
    (h : Inside s u.t ((HJ.Flow.hubble c * τ,0,0) : Input S)) (x p : Coord S) :
    Tendsto (fun t => u.H (ray (HJ.Flow.hubble c * τ) x p t) / t^2) (𝓝[≠] 0)
      (𝓝 (oscillators c τ S (extend x) (extend p))) := by
  rw [← total_energy]
  exact u.quadratic_limit h x p

#print axioms Chart.factor_derivative
#print axioms Chart.cubic_limit
#print axioms Chart.deSitter_limit
end ADM.Quantum.LatticeChart
