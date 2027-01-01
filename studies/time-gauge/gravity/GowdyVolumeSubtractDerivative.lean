import GowdyVolumeSubtractCandidate

/-! # Local current for an arbitrary continuous scalar

The derivative on reciprocal-domain packets tests the signed quadratic
form of the modified interaction at a single time. -/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeFlow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ArealFourier (fourier)

variable {x z : Kin E}

omit [CompleteSpace E] in
private theorem lift_zero (z : Kin E) : Lift (0 : E →L[ℂ] E) z = 0 := by
  apply Lp.ext
  filter_upwards [lift_ae (0 : E →L[ℂ] E) z,Lp.coeFn_zero E 2 (volume : Measure ℝ)]
    with k h h'
  rw [h,h']
  rfl

omit [CompleteSpace E] in
private theorem lift_one (z : Kin E) : Lift (1 : E →L[ℂ] E) z = z := by
  apply Lp.ext
  exact lift_ae (1 : E →L[ℂ] E) z

omit [CompleteSpace E] in
theorem lift_sub (B : E →L[ℂ] E) (q : ℝ) (z : Kin E) :
    Lift (B - q • (1 : E →L[ℂ] E)) z = Lift B z - q • z := by
  apply Lp.ext
  filter_upwards [lift_ae (B - q • (1 : E →L[ℂ] E)) z,Lp.coeFn_sub (Lift B z) (q • z),
    lift_ae B z,Lp.coeFn_smul q z] with k h h' he hs
  rw [h,h',Pi.sub_apply,he,hs,Pi.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]

theorem run_deriv (hz : TimesK z x) :
    HasDerivAt (fun t => run t x) ((-Complex.I) • z) 0 := by
  have hd := dynamics_derivative (scalar E) 0 0 hz
  change HasDerivAt (fun t => run t x) ((-Complex.I) • (Lift (0 : E →L[ℂ] E) (run 0 x) +
    Lift (1 : E →L[ℂ] E) (run 0 z))) 0 at hd
  rwa [lift_zero,lift_one,zero_add,run_zero] at hd

variable (A : Model E) {g : ℝ → ℝ}

theorem adjusted_deriv (hg : Continuous g) (a : ℝ) (hz : TimesK z x) :
    HasDerivAt (fun b => adjusted A g a b x)
      ((-Complex.I) • (Lift (A.P a) x + Lift (A.C a - g a • (1 : E →L[ℂ] E)) z)) a := by
  let f b := -(∫ t in a..b, g t)
  have hf (s : ℝ) : HasDerivAt f (-g s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a s)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).neg
  have he : f a = 0 := by simp [f]
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have h₁ : HasDerivAt (fun t => run t x) ((-Complex.I) • z) (f a) := by
    rw [he]; exact run_deriv hz
  have h₂ : HasDerivAt (fun t => run (f t) ((dynamics A).U a a x))
      ((-g a) • ((-Complex.I) • z)) a := by
    rw [(dynamics A).self]
    exact h₁.scomp a (hf a)
  have h₃ : HasDerivAt (fun t => (dynamics A).U a t x) ((-Complex.I) •
      (Lift (A.P a) x + Lift (A.C a) z)) a := by
    simpa only [(dynamics A).self] using dynamics_derivative A a a hz
  have hd := varying_unitary (fun t => run (f t) (E := E))
    (run_joint.comp ((hc.comp continuous_fst).prodMk continuous_snd)) h₃ h₂
  refine hd.congr_deriv ?_
  simp only [he,run_zero]
  rw [lift_sub,smul_comm (-g a) (-Complex.I),neg_smul (g a),← smul_add,← sub_eq_add_neg,
    add_sub_assoc]

theorem sub_sa (a : ℝ) (r : ℝ) :
    IsSelfAdjoint (A.C a - r • (1 : E →L[ℂ] E)) :=
  (A.C_sa a).sub (IsSelfAdjoint.smul (show IsSelfAdjoint r from rfl)
    (show IsSelfAdjoint (1 : E →L[ℂ] E) by rw [IsSelfAdjoint,star_one]))

/-- A necessary local inequality, assuming the probability cone only for
short forward times at the specified initial time and input. -/
theorem adjusted_nonpos (hg : Continuous g) (a : ℝ) (hz : TimesK z x) (c : ℝ)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), mass c (adjusted A g a (a+h) x) ≤ mass c x) :
    deriv (fun r => weight (A.C a - g a • (1 : E →L[ℂ] E)) c (shift r (fourier z))) 0 ≤ 0 := by
  have hd : HasDerivAt (fun t => fourier (adjusted A g a t x)) ((-Complex.I) •
      (Lift (A.P a) (fourier (adjusted A g a a x)) +
        Lift (A.C a - g a • (1 : E →L[ℂ] E)) (fourier z))) a := by
    apply fourier_rate (f := fun t => adjusted A g a t x) (P := A.P a)
      (C := A.C a - g a • (1 : E →L[ℂ] E)) (z := z) (t := a)
    rw [adjusted_self A g a x]
    exact adjusted_deriv A hg a hz
  have hw : HasDerivAt (fun r => shift r (fourier z))
      (Complex.I • fourier (adjusted A g a a x)) 0 := by
    rw [adjusted_self]
    exact VolumeShift.derivative hz
  have hm := mass_rate hd c
  refine (VolumeFlow.flux (A.P_sa a) (sub_sa A a (g a)) hd hw c).symm.le.trans ?_
  refine hm.deriv.le.trans (le_of_tendsto hm.tendsto_slope_zero_right ?_)
  filter_upwards [he,self_mem_nhdsWithin] with h hh hp
  change h⁻¹ • (mass c (adjusted A g a (a+h) x) - mass c (adjusted A g a a x)) ≤ 0
  rw [smul_eq_mul,adjusted_self A g a x]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (mem_Ioi.mp hp).le)
    (sub_nonpos.mpr hh)

#print axioms lift_sub
#print axioms run_deriv
#print axioms adjusted_deriv
#print axioms sub_sa
#print axioms adjusted_nonpos

end ADM.Gowdy.VolumeSubtract
