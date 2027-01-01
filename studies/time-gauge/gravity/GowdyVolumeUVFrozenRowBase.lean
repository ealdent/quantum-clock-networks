import GowdyVolumeUVFrozenIdent

/-! # The constant-coefficient spinor equations for a frozen Jacobi row -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
open Weyl (phase)
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

private theorem frequencies (g : ℝ) (x y : ℂ) :
    (slow g:ℂ) * ((1+(e g:ℂ))*x + (d g:ℂ)*y) = (g:ℂ)/4 * ((d g:ℂ)*x + (e g:ℂ)*y) ∧
    ((slow g:ℂ)+(gap g:ℂ)) * ((e g:ℂ)*x + (d g:ℂ)*y) =
      (g:ℂ)/4 * ((d g:ℂ)*x + (1+(e g:ℂ))*y) := by
  have hd : (slow g:ℂ) * (d g:ℂ) = (g:ℂ)/4 * (e g:ℂ) := by exact_mod_cast slow_d g
  have he : (slow g:ℂ) * (1+(e g:ℂ)) = (g:ℂ)/4 * (d g:ℂ) := by exact_mod_cast slow_e g
  have hl : (gap g:ℂ) * (d g:ℂ) = (g:ℂ)/4 := by exact_mod_cast gap_d g
  have hm : (gap g:ℂ) * (e g:ℂ) = (slow g:ℂ) := by exact_mod_cast gap_e g
  constructor
  · linear_combination x * he + y * hd
  · linear_combination x * he + y * hd + x * hm + y * hl

private theorem rotating (w t : ℝ) :
    HasDerivAt (fun u : ℝ => phase (-w*u)) (phase (-w*t) * (-(w:ℂ) * Complex.I)) t := by
  simpa only [mul_one,Complex.ofReal_neg] using
    VolumeSubtract.phase_deriv ((hasDerivAt_id' t).const_mul (-w))

theorem du (g t : ℝ) (z : ℂ × ℂ) :
    HasDerivAt (fun u => (spinor g u z).1)
      (Complex.I*(g:ℂ)/4*(spinor g t z).2) t := by
  obtain ⟨h₁,h₂⟩ := frequencies g z.1 z.2
  refine (((rotating (slow g) t).mul_const ((1+(e g:ℂ))*z.1 + (d g:ℂ)*z.2)).fun_sub
    ((rotating (slow g+gap g) t).mul_const ((e g:ℂ)*z.1 + (d g:ℂ)*z.2))).congr_deriv ?_
  simp only [spinor,Complex.ofReal_add]
  linear_combination (-Complex.I * phase (-(slow g)*t)) * h₁ +
    (Complex.I * phase (-(slow g+gap g)*t)) * h₂

theorem dv (g t : ℝ) (z : ℂ × ℂ) :
    HasDerivAt (fun u => (spinor g u z).2)
      (-Complex.I*(g:ℂ)/4*(spinor g t z).1 -
        Complex.I*((g:ℂ)⁻¹+(g:ℂ)/2)*(spinor g t z).2) t := by
  obtain ⟨h₁,h₂⟩ := frequencies g z.2 z.1
  have hc : 2*(slow g:ℂ)+(gap g:ℂ) = (g:ℂ)⁻¹+(g:ℂ)/2 := by exact_mod_cast slow_gap g
  refine (((rotating (slow g+gap g) t).mul_const ((d g:ℂ)*z.1 + (1+(e g:ℂ))*z.2)).fun_sub
    ((rotating (slow g) t).mul_const ((d g:ℂ)*z.1 + (e g:ℂ)*z.2))).congr_deriv ?_
  rw [← hc]
  simp only [spinor,Complex.ofReal_add]
  linear_combination (Complex.I * phase (-(slow g+gap g)*t)) * h₁ -
    (Complex.I * phase (-(slow g)*t)) * h₂

#print axioms du
#print axioms dv

end ADM.Gowdy.VolumeUV.Frozen
