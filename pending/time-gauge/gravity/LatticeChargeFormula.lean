import LatticeChargeBase
import LatticeTTSquare

/-! # Charge of a finite superposition of TT harmonics -/
noncomputable section
namespace ADM.Quantum.LatticeCharge
open TorusSpace Wheeler Filter
open TensorForm (Index Ray vector)
open LatticeTT (mode pol)
open HJ (rescale background movedMomentum movedTangent)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

theorem partial_mode (j : I) (p : LatticeTT.Lattice) (A : Tensor ℝ) (r : ℝ) :
    partialField j (mode p A r) = (p j:ℝ) • mode p A (r + Real.pi / 2) := by
  funext k
  rcases k with _ | ⟨a,b⟩
  · exact (map_zero (chart.d j)).trans (smul_zero (p j:ℝ)).symm
  change (chart.d j).toLinearMap (A a b • LocalHessian.sine p r) =
    (p j:ℝ) • A a b • LocalHessian.sine p (r + Real.pi/2)
  rw [map_smul,LatticeTT.phase_quarter]
  change A a b • chart.d j (LocalHessian.sine p r) = _
  rw [LatticeTT.d_sine,smul_comm]

theorem partial_sine (j : I) (i : Site) :
    partialField j (vector (idx i 0)) = (i.1.val j : ℝ) • vector (idx i 1) := by
  simp only [vector,idx,TensorForm.shift,partial_mode]
  norm_num

theorem partial_cosine (j : I) (i : Site) :
    partialField j (vector (idx i 1)) = -(i.1.val j : ℝ) • vector (idx i 0) := by
  have h := LatticeTT.mode_half_turn i.1.val (pol i.1.val i.2) 0
  rw [zero_add] at h
  simp only [vector,idx,TensorForm.shift,partial_mode]
  norm_num at h ⊢
  rw [h]
  exact (smul_neg _ _).trans (neg_smul _ _).symm

theorem index_eq (i k : Site) (a b : Fin 2) : idx i a = idx k b ↔ i = k ∧ a = b := by
  rcases i with ⟨p,r⟩
  rcases k with ⟨q,s⟩
  simp [idx,and_assoc]

theorem probe (S : Finset Site) (x : Data) {i : Site} (hi : i ∈ S) (b : Fin 2) :
    pairing (synth S x) (vector (idx i b)) = x (idx i b) := by
  have h (a d : Index) : pairing (vector a) (vector d) = if a = d then 1 else 0 := by
    split
    · subst d; exact TensorForm.basis.1 a
    exact TensorForm.basis.2 ‹_›
  rw [synth,map_sum,LinearMap.sum_apply,Finset.sum_eq_single_of_mem i hi]
  · fin_cases b <;> simp [sectionField,map_add,map_smul,h,index_eq]
  · intro k _ ne
    simp [sectionField,map_add,map_smul,h,index_eq,ne]

theorem synth_charge (j : I) (S : Finset Site) (x P : Data) :
    pairing (synth S P) (partialField j (synth S x)) = charge S x P j := by
  conv_lhs => arg 2; rw [synth,map_sum]
  rw [map_sum,charge]
  apply Finset.sum_congr rfl
  intro i hi
  rw [sectionField,map_add,map_smul,map_smul,partial_sine,partial_cosine]
  simp only [map_add,map_smul,smul_eq_mul,probe S P hi,angular]
  ring

theorem scaled_charge (s : ℝ) (j : I) (S : Finset Site) (x P : Data) :
    pairing (Real.exp (-s) • synth S P) (partialField j (Real.exp s • synth S x)) =
      charge S x P j := by
  rw [map_smul pairing,LinearMap.smul_apply,map_smul,map_smul,
    smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul,synth_charge]

/-- Even before taking a limit the spatial constraint on a straight
comoving perturbation equals its exact quadratic term. -/
theorem line_exact (s c : ℝ) (S : Finset Site) (x P : Data) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ j : I,
      let z := region.move (rescale s background) (Real.exp s • synth S x) t
      spatial z (movedMomentum c z (t • Real.exp (-s) • synth S P)) (axisShift j) =
        t^2 * charge S x P j := by
  let z := rescale s background
  let v := Real.exp s • synth S x
  have hv : project region.flip v = v := by rw [show v = _ from rfl,map_smul,projected_synth]
  filter_upwards [region.near z.val z.property v] with t ht j
  have he : (region.move z v t).val = z.val + t • v := by
    simp only [Region.move,dif_pos ht,hv]
  dsimp only
  rw [spatial_move,spatial_axis,he,map_add,background_fixed,zero_add,map_smul pairing,
    LinearMap.smul_apply,map_smul (partialField j) t,
    map_smul (pairing (Real.exp (-s) • synth S P)) t,scaled_charge]
  simp only [smul_eq_mul,pow_two,mul_assoc]

#print axioms probe
#print axioms synth_charge
#print axioms scaled_charge
#print axioms line_exact
end ADM.Quantum.LatticeCharge
