import GowdyVolumeUVOde
import GowdyVolumeUVDenseUnitary
import GowdyVolumeUVAmpState

/-! # The unitary transport of one opposite-frequency pair

Transport preserves the indefinite pairing of the two column data.
Its action on normalized oscillator rays therefore preserves the whole
complex Gram kernel, fixing the phase before dense extension. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

theorem transport_det (w a b : ℝ) (z : Labels) :
    ‖(transport w a b z.val).1‖^2 - ‖(transport w a b z.val).2‖^2 = 1 := by
  have h := (transport_evolves w a z.val).det a b
  rw [transport_self] at h
  exact h.trans z.property

/-- Transport restricted to the determinant-one labels. -/
def labelStep (w a b : ℝ) : Labels ≃ Labels where
  toFun z := ⟨transportEquiv w a b z.val,transport_det w a b z⟩
  invFun z := ⟨transportEquiv w b a z.val,transport_det w b a z⟩
  left_inv z := Subtype.ext (transport_rev w a b z.val)
  right_inv z := Subtype.ext (transport_rev w b a z.val)

theorem labelStep_val (w a b : ℝ) (z : Labels) :
    (labelStep w a b z).val = transport w a b z.val := rfl

theorem labelStep_self (w a : ℝ) (z : Labels) : labelStep w a a z = z :=
  Subtype.ext (transport_self w a z.val)

theorem labelStep_comp (w a b c : ℝ) (z : Labels) :
    labelStep w b c (labelStep w a b z) = labelStep w a c z :=
  Subtype.ext (transport_comp w a b c z.val)

theorem labelStep_joint : Continuous (fun p : (ℝ × ℝ × ℝ) × Labels =>
    labelStep p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  apply Continuous.subtype_mk
  exact transport_continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))

theorem labelStep_gram (w a b : ℝ) (z y : Labels) :
    ⟪ray (labelStep w a b z),ray (labelStep w a b y)⟫_ℂ = ⟪ray z,ray y⟫_ℂ := by
  rw [ray_inner,ray_inner,labelStep_val,labelStep_val,transport_pairing]

def localOp (w a b : ℝ) : Product.Op Oscillator :=
  Classical.choose (ray_unitary (labelStep w a b) (labelStep_gram w a b))

theorem localOp_ray (w a b : ℝ) (z : Labels) :
    localOp w a b (ray z) = ray (labelStep w a b z) :=
  Classical.choose_spec (ray_unitary (labelStep w a b) (labelStep_gram w a b)) z

theorem localOp_unique (w a b : ℝ) (U : Product.Op Oscillator)
    (h : ∀ z, U (ray z) = ray (labelStep w a b z)) : U = localOp w a b :=
  ray_ext fun z => (h z).trans (localOp_ray w a b z).symm

theorem localOp_refl (w a : ℝ) : localOp w a a = LinearIsometryEquiv.refl ℂ Oscillator := by
  apply ray_ext
  intro z
  rw [localOp_ray,labelStep_self]
  rfl

theorem localOp_self (w a : ℝ) (x : Oscillator) : localOp w a a x = x := by
  rw [localOp_refl]
  rfl

theorem localOp_trans (w a b c : ℝ) :
    (localOp w a b).trans (localOp w b c) = localOp w a c := by
  apply ray_ext
  intro z
  rw [LinearIsometryEquiv.trans_apply,localOp_ray,localOp_ray,localOp_ray,labelStep_comp]

theorem localOp_comp (w a b c : ℝ) (x : Oscillator) :
    localOp w b c (localOp w a b x) = localOp w a c x :=
  DFunLike.congr_fun (localOp_trans w a b c) x

theorem localOp_symm (w a b : ℝ) : (localOp w a b).symm = localOp w b a := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (localOp w a b).injective
  rw [LinearIsometryEquiv.apply_symm_apply,localOp_comp,localOp_self]

theorem localOp_state (w a b c : ℝ) :
    localOp w b c ((solve w a).state b) = (solve w a).state c := by
  let z : Labels := ⟨((solve w a).u b,(solve w a).v b),(solve w a).det b⟩
  change localOp w b c (ray z) = _
  rw [localOp_ray,ray,labelStep_val]
  have hz : transport w b c z.val = ((solve w a).u c,(solve w a).v c) :=
    (solve w a).evolves.transport_eq b c
  rw [hz]
  rfl

theorem localOp_vacuum (w a b : ℝ) : localOp w a b (ket 0) = (solve w a).state b := by
  rw [← (solve w a).state_init,localOp_state]

theorem localOp_overlap (w a b : ℝ) :
    ⟪ket 0,localOp w a b (ket 0)⟫_ℂ = (solve w a).vac b := by
  rw [localOp_vacuum,Pair.vacuum_inner]

#print axioms transport_det
#print axioms labelStep
#print axioms labelStep_val
#print axioms labelStep_self
#print axioms labelStep_comp
#print axioms labelStep_joint
#print axioms labelStep_gram
#print axioms localOp
#print axioms localOp_ray
#print axioms localOp_unique
#print axioms localOp_refl
#print axioms localOp_self
#print axioms localOp_trans
#print axioms localOp_comp
#print axioms localOp_symm
#print axioms localOp_state
#print axioms localOp_vacuum
#print axioms localOp_overlap

end ADM.Gowdy.VolumeUV
