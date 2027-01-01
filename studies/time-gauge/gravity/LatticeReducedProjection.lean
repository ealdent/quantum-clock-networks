import LatticeReducedSpectrum

/-! # Restriction to a finite active tensor subspace
Projection preserves the linear pairings and the mixed spatial Hessian
against every member of the active subspace. -/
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
open LatticeCharge (idx probe)
open TensorForm (vector)

def coefficients (A : Tensor R) : Data := fun i => pairing (packT A) (vector i)

def restrictTT (S : Finset Site) (A : Tensor R) := metricField S (coefficients A)

theorem restricted_probe (S : Finset Site) (A : Tensor R) {i : Site} (hi : i ∈ S) (j : Fin 2) :
    pairing (packT (restrictTT S A)) (vector (idx i j)) = pairing (packT A) (vector (idx i j)) := by
  rw [restrictTT,metric_pack,probe _ _ hi]
  rfl

theorem restrict_pair (S : Finset Site) (x : Data) (A : Tensor R) :
    avg (pair (restrictTT S A) (metricField S x)) = avg (pair A (metricField S x)) := by
  rw [← field_pair,← field_pair,metric_pack,synth,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => by
    simp only [LatticeCharge.sectionField,map_add,map_smul,restricted_probe S A hi]

theorem restrict_stiffness (S : Finset Site) (x : Data) (A : Tensor R) :
    pairing (stiffness (packT (metricField S x))) (packT (restrictTT S A)) =
      pairing (stiffness (packT (metricField S x))) (packT A) := by
  rw [metric_pack,stiffness_synth,stiffness_synth]
  exact Finset.sum_congr rfl fun i hi => by rw [restricted_probe _ _ hi,restricted_probe _ _ hi]

def metricMixed (h A : Tensor R) :=
  EinsteinVertex.quadratic (h+A) - EinsteinVertex.quadratic h - EinsteinVertex.quadratic A

theorem metricMixed_eq {h A : Tensor R} (hh : Sym h) (ha : Sym A) :
    metricMixed h A = -pairing (stiffness (packT h)) (packT A) := by
  have e : pairing (stiffness (packT A)) (packT h) = pairing (stiffness (packT h)) (packT A) :=
    HJ.hessianAt_symm HJ.background (HJ.curvature 1) _ _
  rw [metricMixed,curvature_quadratic (sym_plus hh ha),curvature_quadratic hh,
    curvature_quadratic ha]
  rw [← stiffness]
  simp only [map_add,LinearMap.add_apply,e]
  ring

theorem restrict_metricMixed (S : Finset Site) (x : Data) {A : Tensor R} (ha : Sym A) :
    metricMixed (metricField S x) (restrictTT S A) = metricMixed (metricField S x) A := by
  rw [metricMixed_eq (A := restrictTT S A) (metric_tt S x).sym (metric_tt S _).sym,
    metricMixed_eq (metric_tt S x).sym ha,restrict_stiffness]

#print axioms restrict_pair
#print axioms restrict_metricMixed
end ADM.Quantum.LatticeReduced
