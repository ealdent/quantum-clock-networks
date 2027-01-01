import LatticeLiftFlux
import LatticeLiftInverse

/-! # The only mean obstruction

The source at order two is the linearization charge. Later sources
pair a TT derivative with a correction orthogonal to every TT mode. -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
open LatticeCharge (Site Data synth charge partialField)

theorem partial_pack (j : I) (A : Tensor R) :
    partialField j (packT A) = packT (dT chart j A) := by
  funext i
  cases i with
  | none => exact map_zero (chart.d j)
  | some a => rfl

theorem flux_coeff (S : Finset Site) (x : Data) (P : Tensor R) (a : I) :
    avg (flux (metricField S x) P a) = pairing (packT P) (partialField a (synth S x)) := by
  rw [flux_mean,← field_pair,← partial_pack,metric_pack]

theorem charge_mean (S : Finset Site) (x p : Data) (a : I) :
    avg (flux (metricField S x) (metricField S p) a) = charge S x p a := by
  rw [flux_coeff,metric_pack,LatticeCharge.synth_charge]

theorem Correction.no_mean {P : Tensor R} (h : Correction P) (S : Finset Site)
    (x : Data) (a : I) : avg (flux (metricField S x) P a) = 0 := by
  have he (i : TensorForm.Index) : pairing (packT P) (TensorForm.vector i) = 0 := by
    rw [HJ.Sample.pair_symm]
    have hi := TensorForm.forward_ne i.1.property
    exact h.orth hi (LatticeTT.pol_tt hi _) _
  rw [flux_coeff]
  simp only [synth,LatticeCharge.sectionField,map_sum,map_add,map_smul,
    LatticeCharge.partial_sine,LatticeCharge.partial_cosine,he,smul_zero,zero_add,
    Finset.sum_const_zero]

theorem flux_cancel {q P L : Tensor R} (hs : Sym L)
    (hd : divT chart L = fun i => (1/2:ℝ) • flux q P i) (j : I) :
    flux q P j + flux delta L j = 0 := by
  rw [flux_flat hs,hd,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul,add_neg_cancel]

/-- The trace target is arbitrary at each step. -/
theorem correction_exists {q P : Tensor R} (hq : Fourier q) (hp : Fourier P)
    (hm : ∀ j, avg (flux q P j) = 0) {τ : R} (ht : Trig τ) :
    ∃ L, Correction L ∧ pair delta L = τ ∧ ∀ j, flux q P j + flux delta L j = 0 := by
  obtain ⟨L,hl,he,hd⟩ := right_inverse ht
    (b := fun j => (1/2:ℝ) • flux q P j)
    (fun i => (flux_poly hq hp i).scale _) (fun j => by rw [map_smul,hm,smul_zero])
  exact ⟨L,hl,he,flux_cancel hl.sym hd⟩

#print axioms charge_mean
#print axioms Correction.no_mean
#print axioms correction_exists
end ADM.Quantum.LatticeLift
