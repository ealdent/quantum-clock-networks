import LatticeReducedHamiltonian
import DeSitterFlowDynamics

/-! # The de Sitter oscillators as a spectral limit of constrained ADM data -/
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
open TensorForm (Index vector)
open LatticeCharge (idx probe)
open HJ.Flow (hubble size)

def stiffness := HJ.hessianAt HJ.background (HJ.curvature 1)

theorem stiffness_mode (i : Index) :
    stiffness (vector i) = (freqSq i.1.val / 2) • vector i := by
  rw [stiffness,HJ.background,HJ.curvature,HJ.hessianAt_label]
  exact LatticeTT.potential_hessian _ (LatticeTT.pol_tt (TensorForm.forward_ne i.1.property) _) _

theorem stiffness_synth (S : Finset Site) (x : Data) (v : Fields J) :
    pairing (stiffness (synth S x)) v = ∑ i ∈ S,
      (freqSq i.1.val / 2) * (x (idx i 0) * pairing v (vector (idx i 0)) +
        x (idx i 1) * pairing v (vector (idx i 1))) := by
  rw [HJ.Sample.pair_symm,synth,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LatticeCharge.sectionField,map_add,map_smul,stiffness_mode,smul_eq_mul,idx]
  ring

def potential (S : Finset Site) (x : Data) :=
  ∑ i ∈ S, freqSq i.1.val * (x (idx i 0)^2 + x (idx i 1)^2) / 4

theorem potential_eq (S : Finset Site) (x : Data) :
    EinsteinVertex.quadratic (metricField S x) = -potential S x := by
  rw [curvature_quadratic (metric_tt S x).sym,metric_pack,← stiffness,stiffness_synth,
    potential,Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [probe S x hi,probe S x hi]; ring

theorem dual_self (s : ℝ) (U : Tensor R) :
    Real.exp s * avg (pair (dual s U) (dual s U)) =
      (Real.exp s ^ 3)⁻¹ * avg (pair U U) := by
  rw [dual,rate_pair,pair_rate,map_smul,map_smul,smul_eq_mul,smul_eq_mul,Real.exp_neg,
    two_mul,Real.exp_add]
  field_simp

theorem quadratic_eq (s : ℝ) (S : Finset Site) (x p : Data) :
    quadratic s (metricField S x) (metricField S p) =
      (Real.exp s ^ 3)⁻¹ * coordinates S p p + Real.exp s * potential S x := by
  rw [quadratic,mul_sub,dual_self,coordinate_pair,potential_eq,mul_neg,sub_neg_eq_add]

/-- Comoving size a(τ) is read on the homogeneous reference solution. -/
def oscillators (c τ : ℝ) (S : Finset Site) (x p : Data) :=
  ∑ i ∈ S, (HJ.Flow.DeSitter.energy c (LatticeTT.freq i.1.val) τ (x (idx i 0)) (p (idx i 0)) +
    HJ.Flow.DeSitter.energy c (LatticeTT.freq i.1.val) τ (x (idx i 1)) (p (idx i 1)))

theorem total_energy (c τ : ℝ) (S : Finset Site) (x p : Data) :
    quadratic (hubble c * τ) (metricField S x) (metricField S p) = oscillators c τ S x p := by
  rw [quadratic_eq,coordinates,potential,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,oscillators]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HJ.Flow.DeSitter.energy,HJ.Flow.DeSitter.energy,LatticeTT.freq_sq,size]
  ring

theorem deSitter_limit {S : Finset Site} {x p : Data} {c τ : ℝ}
    (u : Solution (hubble c * τ) c S x p) :
    Tendsto (fun t => u.H t / t^2) (𝓝[≠] 0) (𝓝 (oscillators c τ S x p)) := by
  rw [← total_energy]
  exact u.quadratic_limit

#print axioms potential_eq
#print axioms total_energy
#print axioms deSitter_limit
end ADM.Quantum.LatticeReduced
