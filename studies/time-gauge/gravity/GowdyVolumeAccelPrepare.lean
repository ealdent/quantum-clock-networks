import GowdyVolumeAccelBox
import GowdyVolumeTraceBase

/-! # A family in either sign sector, in any prescribed momentum interval -/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor VolumeFlow Filter Real MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ArealFourier Set VolumeTrace

theorem box_first {l r : ℝ} (hlr : l ≤ r) {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (hd : ∀ k, HasDerivAt f (g k) k) (hl : f l = 0) (hr : f r = 0) :
    First (Weyl.fourier (box l r hf)) := by
  let x := Weyl.fourier (box l r hf)
  let y := Weyl.fourier (box l r hg)
  have hx : ⇑x =ᵐ[volume] Weyl.integralF (box l r hf) :=
    scalar_formula (box_integrable l r hf)
  have hy : ⇑y =ᵐ[volume] Weyl.integralF (box l r hg) :=
    scalar_formula (box_integrable l r hg)
  have hm : Measurable (fun q : ℝ => q * ‖x q‖^2) :=
    measurable_id.mul ((Lp.stronglyMeasurable x).norm.measurable.pow_const 2)
  refine (integrable_norm_iff hm.aestronglyMeasurable).mp ?_
  apply (L2.integrable_inner (𝕜 := ℂ) x y).norm.congr
  filter_upwards [hx,hy] with q hq hq'
  rw [hq,hq',box_parts hlr hf hg hd hl hr,RCLike.inner_apply]
  simp only [norm_mul,Complex.norm_conj,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖Weyl.integralF (box l r hf) q‖)]
  ring

theorem first_smul {f : Weyl.H} (h : First f) (c : ℂ) : First (c • f) := by
  refine (Integrable.mul_const h (‖c‖^2)).congr ?_
  filter_upwards [Lp.coeFn_smul c f] with q hq
  rw [hq,Pi.smul_apply,norm_smul]
  ring

theorem first_tensor {f : Weyl.H} (h : First (Weyl.fourier f)) (u : E) :
    First (fourier (tensor f u)) := by
  rw [fourier_tensor]
  refine (Integrable.mul_const h (‖u‖^2)).congr ?_
  filter_upwards [tensor_ae (Weyl.fourier f) u] with q hq
  rw [hq,norm_smul]
  ring

structure Prepared (l r : ℝ) (f g : Weyl.H) : Prop where
  norm_one : ‖f‖ = 1
  reciprocal : Reciprocal f g
  finite : First (Weyl.fourier f)
  support : ∀ᵐ k : ℝ, k ∉ Icc l r → f k = 0 ∧ g k = 0

theorem prepare {l r : ℝ} (hlr : l < r) : ∃ f g : Weyl.H, Prepared l r f g := by
  let G (k : ℝ) := ((k:ℂ)-l) * ((r:ℂ)-k)
  let F (k : ℝ) := (k:ℂ) * G k
  let D (k : ℝ) := G k + (k:ℂ) * (((r:ℂ)-k) - ((k:ℂ)-l))
  have hG : Continuous G := by unfold G; fun_prop
  have hF : Continuous F := Complex.continuous_ofReal.mul hG
  have hD : Continuous D := by unfold D; fun_prop
  have hd (k : ℝ) : HasDerivAt F (D k) k := by
    have h := (hasDerivAt_id' k).ofReal_comp
    have he := h.mul ((h.sub_const (l:ℂ)).mul (h.const_sub (r:ℂ)))
    convert he using 1
    simp only [D,G,Pi.mul_apply]
    push_cast
    ring
  let x := box l r hF
  let y := box l r hG
  let c := (‖x‖:ℂ)⁻¹
  refine ⟨c • x,c • y,?_,?_,?_,?_⟩
  · apply unitVector_norm
    refine box_nonzero hlr hF fun k hk hn => ?_
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hn)
      (mul_ne_zero (sub_ne_zero.mpr (Complex.ofReal_injective.ne hk.1.ne'))
        (sub_ne_zero.mpr (Complex.ofReal_injective.ne hk.2.ne')))
  · unfold Reciprocal
    filter_upwards [Lp.coeFn_smul c x,Lp.coeFn_smul c y,box_ae l r hF,box_ae l r hG]
      with k hx hy he he'
    rw [hx,hy,Pi.smul_apply,Pi.smul_apply,smul_comm]
    unfold x y
    rw [he,he']
    by_cases hk : k ∈ Icc l r <;> simp [hk,F]
  · rw [map_smul]
    exact first_smul (box_first hlr.le hF hD hd (by simp [F,G]) (by simp [F,G])) c
  · filter_upwards [Lp.coeFn_smul c x,Lp.coeFn_smul c y,box_ae l r hF,box_ae l r hG]
      with k hx hy he he' hk
    rw [hx,hy,Pi.smul_apply,Pi.smul_apply]
    unfold x y
    simp [he,he',hk]


#print axioms box_first
#print axioms first_smul
#print axioms first_tensor
#print axioms Prepared
#print axioms prepare
end ADM.Gowdy.VolumeAccel
