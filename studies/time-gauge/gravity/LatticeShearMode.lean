import LatticeShearDirection

/-! # The actual normalized sine and cosine data are planar -/
noncomputable section
namespace ADM.Quantum.LatticeShear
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
open LatticeChart
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)


theorem unit_wave (i : ↥S) (b : Fin 2) :
    field (unitCoord i b) =
    tensor i.val.1.val (LatticeTT.pol i.val.1.val i.val.2) (TensorForm.shift b) := by
  have e : synth S (extend (unitCoord i b)) = TensorForm.vector (idx i.val b) := by
    classical
    rw [synth,Finset.sum_eq_single_of_mem i.val i.property]
    · fin_cases b <;> simp [LatticeCharge.sectionField,extend_at _ _ i.property,unitCoord]
    intro j hj hji
    have h : (⟨j,hj⟩ : ↥S) ≠ i := fun he => hji (congrArg Subtype.val he)
    simp [LatticeCharge.sectionField,extend_at _ _ hj,unitCoord,h]
  rw [LatticeChart.field,metricField,e]
  rfl

theorem mode_spatial {k : Lattice} {B : Tensor ℝ} (h : TT k B) (r : ℝ)
    (j : I) : along k (tensor k B r) j = 0 := by
  simp only [along,tensor,smul_smul,← Finset.sum_smul,h.2.2,zero_smul]

theorem mode_phase (k : Lattice) (B : Tensor ℝ) (r : ℝ)
    (v : Point) (hv : phase k v = 0) : shifted v (tensor k B r) = tensor k B r := by
  have h (x : Point) : phase k (x+v) = phase k x := by
    rw [show phase k (x+v) = phase k x + phase k v by
      simp [phase,mul_add,Finset.sum_add_distrib],hv,add_zero]
  funext i j
  apply eval_ext
  intro x
  rw [shifted,eval_translate,tensor,map_smul,map_smul,sine_eval,sine_eval,h]

theorem unit_planar (i : ↥S) (b : Fin 2) : Planar i.val.1.val (unitCoord i b) := by
  rw [Planar,unit_wave]
  exact ⟨mode_spatial (LatticeTT.pol_tt (TensorForm.forward_ne i.val.1.property) _) _,
    mode_phase _ _ _⟩

theorem unit_norm (i : ↥S) (b : Fin 2) :
    avg (pair (field (unitCoord i b)) (field (unitCoord i b))) = 1 := by
  rw [← field_pair,unit_wave,packT_tensor]
  exact TensorForm.basis.1 (idx i.val b)

theorem Planar.scale {k : Lattice} {p : Coord S} (h : Planar k p) (t : ℝ) :
    Planar k (t • p) := by
  rw [Planar,field_scale]
  constructor
  · intro j
    have e : along k (t • field p) j = t • along k (field p) j := by
      simp only [along,Pi.smul_apply,Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    rw [e,h.1,smul_zero]
  · intro v hv
    rw [shifted_scale,h.2 v hv]

#print axioms unit_planar
#print axioms unit_norm
end ADM.Quantum.LatticeShear
