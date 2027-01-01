import LatticeReducedCurvature
import LatticeReducedKinetic

/-! # First two nonzero coefficients of the exact scale Hamiltonian -/
noncomputable section
namespace ADM.Quantum.LatticeReduced
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeExact
open LatticeCharge (Site Data charge synth)

/-- The scale a is exp s. The TT metric is δ+t h. Its conjugate
comoving momentum is t k, before shifting by the volume gradient. -/
def quadratic (s : ℝ) (h k : Tensor R) :=
  Real.exp s * (avg (pair (dual s k) (dual s k)) - EinsteinVertex.quadratic h)

def cubic (s : ℝ) (h k : Tensor R) :=
  Real.exp s * (kineticCubic h (dual s k) - curvatureCubic h)

variable {S : Finset Site} {x p : Data} {c s : ℝ} (u : Solution s c S x p)

/-- The singularity at t = 0 of H/t² is removable. -/
def Solution.factor (t : ℝ) :=
  Real.exp s * (kineticFactor (metricField S x) (normalized u.δ (dual s (metricField S p)) u.Z) t -
    curvatureFactor (metricField S x) t)

theorem Solution.factorization : ∀ᶠ t in 𝓝 (0:ℝ), u.H t = t^2 * u.factor t := by
  filter_upwards [u.rescaled,curvature_factor (metric_tt S x).sym] with t ht hq
  rw [ht,reducedEnergy,hq,Solution.P,Solution.factor]
  change Real.exp s * (avg (inv (metricField S x) t * kin _ _ _) - _) = _
  rw [kinetic_factor]
  ring

theorem Solution.factor_zero :
    u.factor 0 = quadratic s (metricField S x) (metricField S p) := by
  have ht : pair delta (dual s (metricField S p)) = 0 := by
    rw [dual,pair_rate,(metric_tt S p).trace,smul_zero]
  rw [Solution.factor,curvature_zero,kinetic_start _ (normalized_zero _ _ _) ht]
  rfl

theorem Solution.factor_derivative :
    HasDerivAt u.factor (cubic s (metricField S x) (metricField S p)) 0 :=
  ((kinetic_derivative (metric_tt S x) u.radius u.regular s S p).sub
    (curvature_derivative (metric_tt S x))).const_mul (Real.exp s)

theorem Solution.quadratic_limit :
    Tendsto (fun t => u.H t / t^2) (𝓝[≠] 0)
      (𝓝 (quadratic s (metricField S x) (metricField S p))) := by
  rw [← u.factor_zero]
  refine (u.factor_derivative.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds u.factorization] with t ht he
  change t ≠ 0 at ht
  rw [he]
  field_simp

theorem Solution.cubic_limit :
    Tendsto (fun t => (u.H t - t^2 * quadratic s (metricField S x) (metricField S p)) / t^3)
      (𝓝[≠] 0) (𝓝 (cubic s (metricField S x) (metricField S p))) := by
  refine (hasDerivAt_iff_tendsto_slope.mp u.factor_derivative).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds u.factorization] with t ht he
  change t ≠ 0 at ht
  rw [slope_def_field,sub_zero,u.factor_zero,he]
  field_simp

#print axioms Solution.factor_derivative
#print axioms Solution.quadratic_limit
#print axioms Solution.cubic_limit
end ADM.Quantum.LatticeReduced
