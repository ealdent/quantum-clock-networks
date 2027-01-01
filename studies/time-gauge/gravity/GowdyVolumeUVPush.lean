import GowdyVolumeUVShearBase

/-! # Unitary oscillator action of the bare momentum shear

The shear preserves the complex indefinite pairing on spinors.
Consequently its action on normalized rays preserves their full Gram
kernel. This fixes the unitary action without a scalar phase choice.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 650000

theorem kick_zero (x : ℂ × ℂ) : kick 0 x = x := by
  simp [kick]

theorem kick_add (g h : ℝ) (x : ℂ × ℂ) : kick g (kick h x) = kick (g+h) x := by
  apply Prod.ext <;> simp only [kick,Complex.ofReal_add] <;> ring

theorem kick_pairing (g : ℝ) (x y : ℂ × ℂ) :
    conj (kick g x).1 * (kick g y).1 - conj (kick g x).2 * (kick g y).2 =
      conj x.1 * y.1 - conj x.2 * y.2 := by
  simp only [kick,map_add,map_sub,map_mul,map_div₀,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem kick_det (g : ℝ) (x : ℂ × ℂ) :
    ‖(kick g x).1‖^2 - ‖(kick g x).2‖^2 = ‖x.1‖^2 - ‖x.2‖^2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.conj_mul',Complex.ofReal_sub,Complex.ofReal_pow] using kick_pairing g x x

/-- The shear on determinant-one labels, inverted by changing the sign. -/
def kickLabel (g : ℝ) : Labels ≃ Labels where
  toFun z := ⟨kick g z.val,(kick_det g z.val).trans z.property⟩
  invFun z := ⟨kick (-g) z.val,(kick_det (-g) z.val).trans z.property⟩
  left_inv z := Subtype.ext (by
    change kick (-g) (kick g z.val) = z.val
    rw [kick_add,neg_add_cancel,kick_zero])
  right_inv z := Subtype.ext (by
    change kick g (kick (-g) z.val) = z.val
    rw [kick_add,add_neg_cancel,kick_zero])

theorem kickLabel_val (g : ℝ) (z : Labels) : (kickLabel g z).val = kick g z.val := rfl

theorem kickLabel_zero (z : Labels) : kickLabel 0 z = z := Subtype.ext (kick_zero z.val)

theorem kickLabel_add (g h : ℝ) (z : Labels) :
    kickLabel g (kickLabel h z) = kickLabel (g+h) z :=
  Subtype.ext (kick_add g h z.val)

theorem kickLabel_joint : Continuous (fun p : ℝ × Labels => kickLabel p.1 p.2) := by
  apply Continuous.subtype_mk
  unfold kick
  fun_prop

theorem kickLabel_gram (g : ℝ) (z y : Labels) :
    ⟪ray (kickLabel g z),ray (kickLabel g y)⟫_ℂ = ⟪ray z,ray y⟫_ℂ := by
  rw [ray_inner,ray_inner,kickLabel_val,kickLabel_val,kick_pairing]

/-- Unitary implementing the bare shear on the oscillator. -/
def push (g : ℝ) : Product.Op Oscillator :=
  Classical.choose (ray_unitary (kickLabel g) (kickLabel_gram g))

theorem push_ray (g : ℝ) (z : Labels) :
    push g (ray z) = ray (kickLabel g z) :=
  Classical.choose_spec (ray_unitary (kickLabel g) (kickLabel_gram g)) z

theorem push_trans (g h : ℝ) : (push h).trans (push g) = push (g+h) := by
  apply ray_ext
  intro z
  rw [LinearIsometryEquiv.trans_apply,push_ray,push_ray,push_ray,kickLabel_add]

theorem push_add (g h : ℝ) (x : Oscillator) : push g (push h x) = push (g+h) x :=
  DFunLike.congr_fun (push_trans g h) x

theorem push_refl : push 0 = LinearIsometryEquiv.refl ℂ Oscillator := by
  apply ray_ext
  intro z
  rw [push_ray,kickLabel_zero]
  rfl

theorem push_zero (x : Oscillator) : push 0 x = x := by
  rw [push_refl]
  rfl

theorem push_symm (g : ℝ) : (push g).symm = push (-g) := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (push g).injective
  rw [LinearIsometryEquiv.apply_symm_apply,push_add,add_neg_cancel,push_zero]

theorem push_ray_continuous (z : Labels) : Continuous (fun g : ℝ => push g (ray z)) := by
  simp only [push_ray]
  have hc : Continuous (fun g : ℝ => (g,z)) := continuous_id.prodMk continuous_const
  have hz := kickLabel_joint.comp hc
  have hr := ray_continuous.comp hz
  simpa only [Function.comp_def] using hr

theorem push_joint : Continuous (fun p : ℝ × Oscillator => push p.1 p.2) :=
  ray_joint (A := push) push_ray_continuous

def vacLabel : Labels := ⟨(1,0), by simp⟩

theorem ray_vacLabel : ray vacLabel = ket 0 := by
  refine lp.ext <| funext fun j => ?_
  rw [ray_apply,ket_apply]
  cases j <;> simp [vacLabel]

theorem push_vacuum (g : ℝ) : push g (ket 0) = ray (kickLabel g vacLabel) := by
  rw [← ray_vacLabel,push_ray]

theorem push_overlap (g : ℝ) :
    ⟪ket 0,push g (ket 0)⟫_ℂ = (1 - Complex.I * (g:ℂ)/2)⁻¹ := by
  rw [← ray_vacLabel,push_ray,ray_inner,kickLabel_val]
  simp [vacLabel,kick]

#print axioms kick_zero
#print axioms kick_add
#print axioms kick_pairing
#print axioms kick_det
#print axioms kickLabel
#print axioms kickLabel_val
#print axioms kickLabel_zero
#print axioms kickLabel_add
#print axioms kickLabel_joint
#print axioms kickLabel_gram
#print axioms push
#print axioms push_ray
#print axioms push_trans
#print axioms push_add
#print axioms push_refl
#print axioms push_zero
#print axioms push_symm
#print axioms push_ray_continuous
#print axioms push_joint
#print axioms vacLabel
#print axioms ray_vacLabel
#print axioms push_vacuum
#print axioms push_overlap

end ADM.Gowdy.VolumeUV
