import GowdyVolumeUVFieldBase

/-! # Finite changes of the original field scale by radial squeezing -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

def rescale (t : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  let p := (Real.exp t:ℂ)*(x.1+x.2)
  let q := (Real.exp (-t):ℂ)*(x.1-x.2)
  ((p+q)/2,(p-q)/2)

theorem rescale_inv (t : ℝ) (x : ℂ × ℂ) : rescale (-t) (rescale t x) = x := by
  have ht : (Real.exp t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  apply Prod.ext <;> simp only [rescale,neg_neg,Real.exp_neg,Complex.ofReal_inv] <;>
    field_simp <;> ring

theorem rescale_pair (t : ℝ) (x y : ℂ × ℂ) :
    conj (rescale t x).1 * (rescale t y).1 - conj (rescale t x).2 * (rescale t y).2 =
      conj x.1 * y.1 - conj x.2 * y.2 := by
  have ht : (Real.exp t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [rescale,map_add,map_sub,map_mul,map_div₀,map_inv₀,map_ofNat,Complex.conj_ofReal,
    Real.exp_neg,Complex.ofReal_inv]
  field_simp
  ring

theorem rescale_det (t : ℝ) (x : ℂ × ℂ) :
    ‖(rescale t x).1‖^2 - ‖(rescale t x).2‖^2 = ‖x.1‖^2 - ‖x.2‖^2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.conj_mul',Complex.ofReal_sub,Complex.ofReal_pow] using rescale_pair t x x

def squeezeLabel (t : ℝ) : Labels ≃ Labels where
  toFun z := ⟨rescale t z.val,(rescale_det t z.val).trans z.property⟩
  invFun z := ⟨rescale (-t) z.val,(rescale_det (-t) z.val).trans z.property⟩
  left_inv z := Subtype.ext (rescale_inv t z.val)
  right_inv z := Subtype.ext (by simpa using rescale_inv (-t) z.val)

theorem squeeze_gram (t : ℝ) (z y : Labels) :
    ⟪ray (squeezeLabel t z),ray (squeezeLabel t y)⟫_ℂ = ⟪ray z,ray y⟫_ℂ := by
  rw [ray_inner,ray_inner]
  exact congrArg Inv.inv (rescale_pair t z.val y.val)

def squeeze (t : ℝ) : Op Oscillator :=
  Classical.choose (ray_unitary (squeezeLabel t) (squeeze_gram t))

theorem squeeze_ray (t : ℝ) (z : Labels) : squeeze t (ray z) = ray (squeezeLabel t z) :=
  Classical.choose_spec (ray_unitary (squeezeLabel t) (squeeze_gram t)) z

theorem rescale_kick (a b : ℝ) (x : ℂ × ℂ) :
    rescale ((b-a)/2) (kick (2*Real.exp (-a)) x) =
      kick (2*Real.exp (-b)) (rescale ((b-a)/2) x) := by
  have h : Real.exp (-a) * Real.exp (-((b-a)/2)) = Real.exp (-b) * Real.exp ((b-a)/2) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have h' := congrArg Complex.ofReal h
  simp only [Complex.ofReal_mul] at h'
  apply Prod.ext <;> simp only [rescale,kick,Complex.ofReal_mul,Complex.ofReal_ofNat]
  · linear_combination (-Complex.I * (x.1+x.2)) * h'
  · linear_combination (Complex.I * (x.1+x.2)) * h'

theorem squeeze_gate (a b : ℝ) (v : Oscillator) :
    squeeze ((b-a)/2) (gate a v) = gate b (squeeze ((b-a)/2) v) := by
  let S := squeeze ((b-a)/2)
  have he : (gate a).trans S = S.trans (gate b) := by
    apply ray_ext
    intro z
    simp only [LinearIsometryEquiv.trans_apply,gate,S,push_ray,squeeze_ray]
    exact congrArg ray (Subtype.ext (rescale_kick a b z.val))
  exact DFunLike.congr_fun he v

#print axioms rescale_inv
#print axioms rescale_pair
#print axioms rescale_det
#print axioms squeeze_gram
#print axioms squeeze_ray
#print axioms rescale_kick
#print axioms squeeze_gate

end ADM.Gowdy.VolumeUV.Field
