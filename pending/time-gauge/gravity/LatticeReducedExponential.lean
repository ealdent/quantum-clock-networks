import LatticeReducedCotangent

/-! # Recovering the exponential-coordinate Einstein vertex
The correction to the quadratic term is essential. This identity compares
finite Taylor coefficients, without assuming a joint nonlinear chart. -/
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
open EinsteinVertex (secondMetric gradient raised contract_add₂ contract_add₃
  gradient_add gradient_second first_add)

theorem curvature_change (h : Tensor R) :
    curvatureCubic h + metricMixed h (secondMetric h) = EinsteinVertex.cubic h := by
  have e (A : Tensor R) (G : Connection R) : raised (-A) G = -raised A G := by
    rw [← neg_one_smul R A,EinsteinVertex.raised_mul₁]
    exact neg_one_smul R (raised A G)
  simp only [curvatureCubic,connectionLinear,metricMixed,EinsteinVertex.quadratic,
    EinsteinVertex.cubic,EinsteinVertex.ordered,EinsteinVertex.kernel,
    EinsteinVertex.cross,sub_eq_add_neg,e,gradient_add,gradient_second,first_add,
    contract_add₂,contract_add₃,map_add]
  ring

theorem kinetic_change (s : ℝ) (S : Finset Site) (h : Tensor R) (p : Data) :
    let k := metricField S p
    kineticCubic h (dual s k) + 2 * avg (pair (dual s (pChange S h k)) (dual s k)) = 0 := by
  let a := Real.exp (-(2*s))
  have l (A B : Tensor R) : act (a • A) B = a • act A B := by
    rw [EinsteinKinetic.T_scale,scale_act,EinsteinKinetic.T_scale a (act A B)]
  have r (A B : Tensor R) : act A (a • B) = a • act A B := by
    rw [EinsteinKinetic.T_scale,act_scale,EinsteinKinetic.T_scale a (act A B)]
  dsimp only [kineticCubic,pChange,dual]
  rw [show Real.exp (-(2*s)) = a from rfl,l,r,← smul_add,rate_pair,pair_rate,rate_pair,
    pair_rate,map_smul,map_smul,map_smul,map_smul,restrict_pair]
  rw [← neg_one_smul ℝ (symmetricProduct _ _),symmetricProduct,rate_pair,rate_pair,
    map_smul,map_smul,pair_comm _ (metricField S p)]
  simp only [smul_eq_mul]
  ring

def mixed (s : ℝ) (h k A B : Tensor R) :=
  quadratic s (h+A) (k+B) - quadratic s h k - quadratic s A B

theorem mixed_eq (s : ℝ) (h k A B : Tensor R) :
    mixed s h k A B = Real.exp s *
      (2 * avg (pair (dual s B) (dual s k)) - metricMixed h A) := by
  have e : dual s (k+B) = dual s k + dual s B := smul_add _ _ _
  simp only [mixed,quadratic,e,add_pair,pair_add,pair_comm (dual s k) (dual s B),
    map_add,metricMixed]
  ring

/-- Composing the affine cubic Hamiltonian jet with the quadratic TT
cotangent change gives precisely the negative of the spatial Einstein
vertex. All TT directions used in this comparison are on S. -/
theorem exponential_cubic (s : ℝ) (S : Finset Site) (x p : Data) :
    let h := metricField S x
    let k := metricField S p
    cubic s h k + mixed s h k (qChange S h) (pChange S h k) =
      -(Real.exp s * EinsteinVertex.cubic h) := by
  dsimp only [cubic,qChange]
  rw [mixed_eq,restrict_metricMixed S x (secondSym (metric_tt S x).sym),
    ← curvature_change]
  have ek := kinetic_change s S (metricField S x) p
  dsimp only at ek
  linear_combination Real.exp s * ek

#print axioms curvature_change
#print axioms kinetic_change
#print axioms exponential_cubic
end ADM.Quantum.LatticeReduced
