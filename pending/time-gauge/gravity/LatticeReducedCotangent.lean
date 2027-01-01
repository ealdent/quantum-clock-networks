import LatticeReducedProjection

/-! # Quadratic part of the cotangent change of TT coordinates -/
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

def symmetricProduct (h k : Tensor R) : Tensor R :=
  (1/2:ℝ) • (act h k + act k h)

def qChange (S : Finset Site) (h : Tensor R) := restrictTT S (secondMetric h)
def pChange (S : Finset Site) (h k : Tensor R) := restrictTT S (-symmetricProduct h k)
def qDifferential (S : Finset Site) (h U : Tensor R) := restrictTT S (symmetricProduct h U)

theorem secondSym {h : Tensor R} (hh : Sym h) : Sym (secondMetric h) := by
  have e : transpose (act h h) = act h h := by rw [transpose_act,sym_transpose hh]
  exact sym_scale (fun i j => congrFun (congrFun e j) i) _

theorem self_adjoint {h : Tensor R} (hh : Sym h) (k U : Tensor R) :
    pair (symmetricProduct h k) U = pair k (symmetricProduct h U) := by
  rw [symmetricProduct,symmetricProduct,rate_pair,pair_rate,add_pair,pair_add,
    pair_act k h U,pair_act_right k U h,sym_transpose hh]

theorem second_expansion (h U : Tensor R) (t : ℝ) :
    secondMetric (h + t • U) = secondMetric h + t • symmetricProduct h U +
      t^2 • secondMetric U := by
  have l (A B : Tensor R) : act (t • A) B = t • act A B := by
    rw [EinsteinKinetic.T_scale,scale_act,EinsteinKinetic.T_scale t (act A B)]
  have r (A B : Tensor R) : act A (t • B) = t • act A B := by
    rw [EinsteinKinetic.T_scale,act_scale,EinsteinKinetic.T_scale t (act A B)]
  simp only [secondMetric,symmetricProduct,act_add,add_act,l,r,smul_add,smul_smul]
  module

theorem restrict_add (S : Finset Site) (A B : Tensor R) :
    restrictTT S (A+B) = restrictTT S A + restrictTT S B := by
  have e : coefficients (A+B) = coefficients A + coefficients B := by
    funext i
    simp only [coefficients,map_add,LinearMap.add_apply,Pi.add_apply]
  rw [restrictTT,restrictTT,restrictTT,e,metricField,metricField,metricField]
  have v : synth S (coefficients A + coefficients B) = synth S (coefficients A) +
      synth S (coefficients B) := by
    simp only [synth,LatticeCharge.sectionField,Pi.add_apply,add_smul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by abel
  rw [v]
  rfl

theorem restrict_scale (S : Finset Site) (A : Tensor R) (t : ℝ) :
    restrictTT S (t • A) = t • restrictTT S A := by
  have e : coefficients (t • A) = t • coefficients A := by
    funext i
    simp only [coefficients,map_smul,LinearMap.smul_apply,Pi.smul_apply]
  rw [restrictTT,restrictTT,e,metricField,metricField,synth_scale]
  rfl

theorem qChange_expansion (S : Finset Site) (h U : Tensor R) (t : ℝ) :
    qChange S (h+t • U) = qChange S h + t • qDifferential S h U + t^2 • qChange S U := by
  simp only [qChange,qDifferential,second_expansion,restrict_add,restrict_scale]

/-- Exactly the degree-three correction to the canonical one-form when
both coordinates and momenta are counted as degree one. -/
theorem canonical_change (S : Finset Site) (x p y : Data) :
    let h := metricField S x
    let k := metricField S p
    let U := metricField S y
    avg (pair (pChange S h k) U) + avg (pair k (qDifferential S h U)) = 0 := by
  dsimp only [pChange,qDifferential]
  rw [restrict_pair,pair_comm (metricField S p),restrict_pair,pair_comm _ (metricField S p),
    ← self_adjoint (metric_tt S x).sym]
  rw [← neg_one_smul ℝ (symmetricProduct _ _),rate_pair,map_smul,neg_one_smul,neg_add_cancel]

#print axioms qChange_expansion
#print axioms canonical_change
end ADM.Quantum.LatticeReduced
