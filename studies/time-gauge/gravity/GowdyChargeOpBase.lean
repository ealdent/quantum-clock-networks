import GowdyChargeOpUnit

/-! # Charge sector propagation and bare shear -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
open Weyl (phase phase_add phase_zero)

/-- Label transport before restoring the unpaired energy. -/
def base (d : ℕ) (w a b : ℝ) : Product.Op Oscillator :=
  Classical.choose (state_unitary d (labelStep w a b) (labelStep_gram w a b))

theorem base_state (d : ℕ) (w a b : ℝ) (z : Labels) :
    base d w a b (state d z) = state d (labelStep w a b z) :=
  Classical.choose_spec (state_unitary d (labelStep w a b) (labelStep_gram w a b)) z

def evolve (d : ℕ) (w a b : ℝ) : Product.Op Oscillator :=
  phased (offset d w a b) (base d w a b)

theorem evolve_state (d : ℕ) (w a b : ℝ) (z : Labels) :
    evolve d w a b (state d z) = phase (offset d w a b) • state d (labelStep w a b z) := by
  rw [evolve,phased_apply,base_state]

theorem evolve_refl (d : ℕ) (w a : ℝ) :
    evolve d w a a = LinearIsometryEquiv.refl ℂ Oscillator := by
  apply state_ext d
  intro z
  rw [evolve_state,labelStep_self,offset,sub_self,mul_zero,phase_zero,one_smul]
  rfl

theorem evolve_self (d : ℕ) (w a : ℝ) (x : Oscillator) : evolve d w a a x = x := by
  rw [evolve_refl]
  rfl

theorem evolve_trans (d : ℕ) (w a b c : ℝ) :
    (evolve d w a b).trans (evolve d w b c) = evolve d w a c := by
  apply state_ext d
  intro z
  rw [LinearIsometryEquiv.trans_apply,evolve_state,map_smul,evolve_state,evolve_state,
    labelStep_comp,smul_smul,← phase_add]
  rw [show offset d w a b + offset d w b c = offset d w a c by unfold offset; ring]

theorem evolve_comp (d : ℕ) (w a b c : ℝ) (x : Oscillator) :
    evolve d w b c (evolve d w a b x) = evolve d w a c x :=
  DFunLike.congr_fun (evolve_trans d w a b c) x

theorem evolve_symm (d : ℕ) (w a b : ℝ) : (evolve d w a b).symm = evolve d w b a := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (evolve d w a b).injective
  rw [LinearIsometryEquiv.apply_symm_apply,evolve_comp,evolve_self]

theorem evolve_neutral (w a b : ℝ) : evolve 0 w a b = localOp w a b := by
  apply state_ext 0
  intro z
  rw [evolve_state,state_zero,state_zero,localOp_ray]
  simp [offset,phase_zero]

/-- The uncentered shear in the charge sector of magnitude `d`. -/
def shift (d : ℕ) (g : ℝ) : Product.Op Oscillator :=
  Classical.choose (state_unitary d (kickLabel g) (kickLabel_gram g))

theorem shift_state (d : ℕ) (g : ℝ) (z : Labels) :
    shift d g (state d z) = state d (kickLabel g z) :=
  Classical.choose_spec (state_unitary d (kickLabel g) (kickLabel_gram g)) z

theorem shift_refl (d : ℕ) : shift d 0 = LinearIsometryEquiv.refl ℂ Oscillator := by
  apply state_ext d
  intro z
  rw [shift_state,kickLabel_zero]
  rfl

theorem shift_zero (d : ℕ) (x : Oscillator) : shift d 0 x = x := by
  rw [shift_refl]
  rfl

theorem shift_trans (d : ℕ) (g h : ℝ) : (shift d h).trans (shift d g) = shift d (g+h) := by
  apply state_ext d
  intro z
  rw [LinearIsometryEquiv.trans_apply,shift_state,shift_state,shift_state,kickLabel_add]

theorem shift_add (d : ℕ) (g h : ℝ) (x : Oscillator) :
    shift d g (shift d h x) = shift d (g+h) x :=
  DFunLike.congr_fun (shift_trans d g h) x

theorem shift_symm (d : ℕ) (g : ℝ) : (shift d g).symm = shift d (-g) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (shift d g).injective
  rw [LinearIsometryEquiv.apply_symm_apply,shift_add,add_neg_cancel,shift_zero]

theorem shift_neutral (g : ℝ) : shift 0 g = push g := by
  apply state_ext 0
  intro z
  rw [shift_state,state_zero,state_zero,push_ray]

#print axioms base
#print axioms base_state
#print axioms evolve
#print axioms evolve_state
#print axioms evolve_refl
#print axioms evolve_self
#print axioms evolve_trans
#print axioms evolve_comp
#print axioms evolve_symm
#print axioms evolve_neutral
#print axioms shift
#print axioms shift_state
#print axioms shift_refl
#print axioms shift_zero
#print axioms shift_trans
#print axioms shift_add
#print axioms shift_symm
#print axioms shift_neutral

end ADM.Gowdy.VolumeUV.Charged
