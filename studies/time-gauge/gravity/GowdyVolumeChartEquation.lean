import GowdyVolumeChartCalculus

/-! # First-order flux equations in local volume coordinates

The log-area derivative appears only on the first component. No
derivative of the chosen factor is required. The regularity statements
are strong derivatives in E and F. -/

noncomputable section
namespace ADM.Gowdy.VolumeChart
open Filter History MeasureTheory Set VolumeProp VolumeTrace VolumeFlow VolumeCurrent
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {A : Model E} {x z w : Kin E}

private theorem root_ne : (Real.sqrt α : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr α_pos).ne'

private theorem inverse_times_root :
    (α : ℂ)⁻¹ * (Real.sqrt α : ℂ) = (Real.sqrt α : ℂ)⁻¹ := by
  have h : (Real.sqrt α : ℂ) * (Real.sqrt α : ℂ) = (α : ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt α_pos.le]
  conv_lhs => lhs; arg 1; rw [← h]
  rw [mul_inv,mul_assoc,inv_mul_cancel₀ root_ne,mul_one]

omit [CompleteSpace E] in
private theorem cancel_rate (u : E) : Complex.I • (-Complex.I) • u = u := by
  rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

omit [CompleteSpace E] in
private theorem rearrange (p q y : E) :
    y = (α : ℂ)⁻¹ • (p - (p + (Real.sqrt α : ℂ) • q - (α : ℂ) • y)) +
      (Real.sqrt α : ℂ)⁻¹ • q := by
  have he : p - (p + (Real.sqrt α : ℂ) • q - (α : ℂ) • y) =
      (α : ℂ) • y - (Real.sqrt α : ℂ) • q := by abel
  rw [he,smul_sub,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr α_pos.ne'),
    smul_smul,inverse_times_root,sub_add_cancel]

theorem f_equation (G : Factor A F) (R a b c : ℝ) (hz : TimesK z x) (hw : TimesK x w) :
    Complex.I • deriv (fun t => f A R a x b t) c =
      (α : ℂ)⁻¹ • (A.P b (f A R a x b c) -
        Complex.I • deriv (fun t => f A R a x t c) b) +
      (Real.sqrt α : ℂ)⁻¹ • ContinuousLinearMap.adjoint (G.B b) (g G R a z b c) := by
  rw [(f_volume A R a b c hw).deriv,(f_area G R a b c hz hw).deriv,cancel_rate,cancel_rate]
  exact rearrange _ _ _

theorem g_equation (G : Factor A F) (R a b c : ℝ) (hz : TimesK z x) :
    Complex.I • deriv (fun t => g G R a z b t) c =
      (Real.sqrt α : ℂ)⁻¹ • G.B b (f A R a x b c) := by
  rw [(g_volume G R a b c hz).deriv,cancel_rate,f,map_smul,inv_smul_smul₀ root_ne]

theorem f_local (G : Factor A F) (R a b c : ℝ) (hz : TimesK z x) (hw : TimesK x w) :
    HasDerivAt (fun t => f A R a x b t)
      ((-Complex.I) • ((α : ℂ)⁻¹ • (A.P b (f A R a x b c) -
        Complex.I • deriv (fun t => f A R a x t c) b) +
        (Real.sqrt α : ℂ)⁻¹ • ContinuousLinearMap.adjoint (G.B b) (g G R a z b c))) c := by
  rw [← f_equation G R a b c hz hw,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  exact (f_volume A R a b c hw).differentiableAt.hasDerivAt

theorem g_local (G : Factor A F) (R a b c : ℝ) (hz : TimesK z x) :
    HasDerivAt (fun t => g G R a z b t)
      ((-Complex.I) • ((Real.sqrt α : ℂ)⁻¹ • G.B b (f A R a x b c))) c := by
  rw [f,map_smul,inv_smul_smul₀ root_ne]
  exact g_volume G R a b c hz

#print axioms f_equation
#print axioms g_equation
#print axioms f_local
#print axioms g_local

end ADM.Gowdy.VolumeChart
