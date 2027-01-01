import GowdyVolumeChartEquation

/-! # Pointwise local conservation of the crossing current

Both derivatives hold on the whole coordinate plane for each fixed finite
readout band. Only the two signed multiplication relations are required
on the input vectors. -/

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

private theorem pair_rate {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : ℝ → H} {v : H} {t : ℝ} (hu : HasDerivAt u ((-Complex.I) • v) t)
    {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) :
    HasDerivAt (fun r => (⟪u r,D (u r)⟫_ℂ).re) (2 * (⟪u t,D v⟫_ℂ).im) t := by
  have hd : HasDerivAt (fun r => (⟪u r,D (u r)⟫_ℂ).re)
      ((⟪u t,D ((-Complex.I) • v)⟫_ℂ).re + (⟪(-Complex.I) • v,D (u t)⟫_ℂ).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu.inner ℂ (VolumeFlow.compose D hu))
  have he : (⟪(-Complex.I) • v,D (u t)⟫_ℂ).re = (⟪u t,D ((-Complex.I) • v)⟫_ℂ).re := by
    have h (a d : H) : ⟪D a,d⟫_ℂ = ⟪a,D d⟫_ℂ := hD.isSymmetric a d
    rw [← h ((-Complex.I) • v) (u t),← inner_conj_symm (u t),Complex.conj_re]
  rw [he,← two_mul,map_smul,inner_smul_right,Complex.mul_re] at hd
  simpa only [Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,neg_zero,
    zero_mul,neg_mul,one_mul,zero_sub,neg_neg] using hd

private theorem square_rate {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : ℝ → H} {v : H} {t : ℝ} (hu : HasDerivAt u ((-Complex.I) • v) t) :
    HasDerivAt (fun r => ‖u r‖^2) (2 * (⟪u t,v⟫_ℂ).im) t := by
  have h := pair_rate hu (D := (1 : H →L[ℂ] H)) (by rw [IsSelfAdjoint,star_one])
  have he (x : H) : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simpa only [ContinuousLinearMap.one_apply,he] using h

variable {x z w : Kin E}

theorem current_rate (R c : ℝ) {C : E →L[ℂ] E} (hc : IsSelfAdjoint C)
    (hz : TimesK z x) (hw : TimesK x w) :
    HasDerivAt (fun t => current C R t x z)
      (α * (2 * (⟪T R c x,T R c w⟫_ℂ).im) + 2 * (⟪T R c z,C (T R c x)⟫_ℂ).im) c :=
  ((square_rate (T_rate R c hw)).const_mul α).add (pair_rate (T_rate R c hz) hc)

private theorem symmetric_flip {P : E →L[ℂ] E} (hp : IsSelfAdjoint P) (u v : E) :
    (⟪u,P v⟫_ℂ).im = -(⟪v,P u⟫_ℂ).im := by
  have h : ⟪P u,v⟫_ℂ = ⟪u,P v⟫_ℂ := hp.isSymmetric u v
  rw [← h,← inner_conj_symm v,Complex.conj_im,neg_neg]

theorem conservation (A : Model E) (R a b c : ℝ) (hz : TimesK z x) (hw : TimesK x w) :
    deriv (fun t => ‖T R c ((history A).U a t x)‖^2) b +
      deriv (fun t => current (A.C b) R t ((history A).U a b x) ((history A).U a b z)) c = 0 := by
  rw [(square_rate (T_fibre R a b c A hz hw)).deriv,
    (current_rate R c (A.C_sa b) (preserved A a b hz) (preserved A a b hw)).deriv,
    inner_sub_right,inner_add_right,inner_smul_right,Complex.sub_im,Complex.add_im,Complex.im_ofReal_mul]
  have hp := symmetric_flip (A.P_sa b) (T R c ((history A).U a b x))
    (T R c ((history A).U a b x))
  have hc := symmetric_flip (A.C_sa b) (T R c ((history A).U a b x))
    (T R c ((history A).U a b z))
  linarith

#print axioms current_rate
#print axioms conservation

end ADM.Gowdy.VolumeChart
