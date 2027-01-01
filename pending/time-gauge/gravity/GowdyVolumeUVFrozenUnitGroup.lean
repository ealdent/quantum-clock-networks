import GowdyVolumeUVFrozenIdent

/-! # Frozen spinor group and its invariant indefinite Hermitian form -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
open Weyl (phase phase_add phase_star phase_cont)
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 850000

/-- The slow spectral projection in spinor coordinates. -/
private def project (g : ℝ) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun z := ((1+(e g:ℂ))*z.1 + (d g:ℂ)*z.2, -((d g:ℂ)*z.1 + (e g:ℂ)*z.2))
  map_add' z w := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' c z := by
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_mul] <;>
      ring

private theorem project_idem (g : ℝ) (z : ℂ × ℂ) :
    project g (project g z) = project g z := by
  have h : (d g:ℂ)^2 = (e g:ℂ)*(1+(e g:ℂ)) := by exact_mod_cast d_sq g
  apply Prod.ext <;> simp only [project,LinearMap.coe_mk,AddHom.coe_mk]
  · linear_combination -z.1 * h
  · linear_combination -z.2 * h

private theorem resolve (g t : ℝ) (z : ℂ × ℂ) :
    spinor g t z = phase (-(slow g)*t) • project g z +
      phase (-(slow g+gap g)*t) • (z - project g z) := by
  apply Prod.ext <;>
    simp only [spinor,project,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

private theorem project_spinor (g t : ℝ) (z : ℂ × ℂ) :
    project g (spinor g t z) = phase (-(slow g)*t) • project g z := by
  rw [resolve,map_add,map_smul,map_smul,map_sub,project_idem,sub_self,smul_zero,add_zero]

theorem spinor_comp (g t u : ℝ) (z : ℂ × ℂ) :
    spinor g t (spinor g u z) = spinor g (t+u) z := by
  rw [resolve,project_spinor,resolve,add_sub_cancel_left,resolve,smul_smul,smul_smul,
    ← phase_add,← phase_add,← mul_add,← mul_add]

theorem spinor_inv (g t : ℝ) (z : ℂ × ℂ) : spinor g (-t) (spinor g t z) = z := by
  rw [spinor_comp,neg_add_cancel,spinor_zero]

private theorem spinor_adjoint (g t : ℝ) (z w : ℂ × ℂ) :
    conj (spinor g t z).1 * w.1 - conj (spinor g t z).2 * w.2 =
      conj z.1 * (spinor g (-t) w).1 - conj z.2 * (spinor g (-t) w).2 := by
  have hp (r : ℝ) : conj (phase (r*t)) = phase (r*(-t)) := by
    rw [starRingEnd_apply,phase_star,mul_neg]
  simp only [spinor,map_sub,map_add,map_mul,map_one,Complex.conj_ofReal,hp]
  ring

theorem spinor_pairing (g t : ℝ) (z w : ℂ × ℂ) :
    conj (spinor g t z).1 * (spinor g t w).1 - conj (spinor g t z).2 * (spinor g t w).2 =
      conj z.1 * w.1 - conj z.2 * w.2 := by
  rw [spinor_adjoint,spinor_inv]

theorem spinor_det (g t : ℝ) (z : Labels) :
    ‖(spinor g t z.val).1‖^2 - ‖(spinor g t z.val).2‖^2 = 1 := by
  refine Eq.trans ?_ z.property
  apply Complex.ofReal_injective
  simpa only [Complex.conj_mul',Complex.ofReal_sub,Complex.ofReal_pow] using
    spinor_pairing g t z.val z.val

#print axioms spinor_comp
#print axioms spinor_inv
#print axioms spinor_pairing
#print axioms spinor_det

end ADM.Gowdy.VolumeUV.Frozen
