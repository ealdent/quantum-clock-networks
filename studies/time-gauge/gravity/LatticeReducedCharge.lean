import LatticeReducedExponential
import LatticeChargeGenerator

/-! # Exact canonical and residual-translation identities in mixed variables
The free variables here are the exponential coordinate x and affine
momentum p. No inverse coordinate map is required. -/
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
open EinsteinVertex (secondMetric)
open LatticeCharge (partialField partial_skew synth_charge idx partial_sine partial_cosine)

theorem restrict_partial (S : Finset Site) (x : Data) (A : Tensor R) (j : I) :
    pairing (packT (restrictTT S A)) (partialField j (synth S x)) =
      pairing (packT A) (partialField j (synth S x)) := by
  rw [synth,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => by
    simp only [LatticeCharge.sectionField,map_add,map_smul,partial_sine,partial_cosine,
      restricted_probe S A hi]

theorem second_partial (h : Tensor R) (j : I) :
    dT chart j (secondMetric h) = symmetricProduct h (dT chart j h) := by
  have e : dT chart j (secondMetric h) = (1/2:ℝ) • dT chart j (act h h) := by
    funext i l
    simp only [dT,secondMetric,Pi.smul_apply,Derivation.map_smul]
  rw [e,dT_act,add_comm]
  rfl

/-- A generating function in mixed coordinates with a free real coefficient b.
qDifferential is the genuine quadratic derivative by qChange_expansion. -/
theorem cotangent (S : Finset Site) (x p y : Data) (b : ℝ) :
    let h := metricField S x
    let k := metricField S p
    let U := metricField S y
    avg (pair (k + (-b) • pChange S h k) U) =
      avg (pair k (U + b • qDifferential S h U)) := by
  have e := canonical_change S x p y
  dsimp only at e ⊢
  rw [add_pair,rate_pair,pair_add,pair_rate,map_add,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  linear_combination -b * e

theorem cotangent_generator (S : Finset Site) (x p : Data) (j : I) :
    let h := metricField S x
    let k := metricField S p
    charge S (coefficients (secondMetric h)) p j +
      charge S x (coefficients (-symmetricProduct h k)) j = 0 := by
  let h := metricField S x
  let k := metricField S p
  dsimp only
  rw [← synth_charge,← synth_charge,partial_skew j _ (synth S p),
    ← metric_pack S (coefficients (secondMetric h)),
    ← metric_pack S (coefficients (-symmetricProduct h k))]
  change -pairing (packT (restrictTT S (secondMetric h))) (partialField j (synth S p)) +
    pairing (packT (restrictTT S (-symmetricProduct h k))) (partialField j (synth S x)) = 0
  rw [restrict_partial,restrict_partial,← partial_skew,← metric_pack S x,← metric_pack S p,
    partial_pack,partial_pack,field_pair,field_pair,second_partial]
  change avg (pair k (symmetricProduct h (dT chart j h))) +
    avg (pair (-symmetricProduct h k) (dT chart j h)) = 0
  rw [← self_adjoint (metric_tt S x).sym,← neg_one_smul ℝ (symmetricProduct h k),
    rate_pair,map_smul,neg_one_smul,add_neg_cancel]

/-- Equality of the full charge vector for these paired inputs. -/
theorem charge_change (S : Finset Site) (x p : Data) (b : ℝ) :
    let h := metricField S x
    let k := metricField S p
    charge S (x + b • coefficients (secondMetric h)) p =
      charge S x (p + (-b) • coefficients (-symmetricProduct h k)) := by
  funext j
  have e := cotangent_generator S x p j
  dsimp only at e ⊢
  rw [← synth_charge,← synth_charge,LatticeCharge.synth_add,LatticeCharge.synth_add,
    synth_scale,synth_scale,map_add,map_smul,map_add,map_smul,map_add pairing,map_smul pairing,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,synth_charge,
    synth_charge,synth_charge]
  linear_combination b * e

#print axioms cotangent
#print axioms charge_change
end ADM.Quantum.LatticeReduced
