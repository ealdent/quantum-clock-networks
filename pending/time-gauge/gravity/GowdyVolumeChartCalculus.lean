import GowdyVolumeChartBase

/-! # Strong derivatives of the volume traces

Multiplication by k differentiates the local Fourier amplitude through a
bounded trace after modulation. The reciprocal-scale and linear-scale
domain hypotheses alone suffice, since the readout already cuts the band. -/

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

variable {x z w : Kin E}

theorem T_lift (R c : ℝ) (C : E →L[ℂ] E) (x : Kin E) :
    T R c (Lift C x) = C (T R c x) := by
  have h : IntegrableOn (fun k => Weyl.phase (-c*k) • x k) (Icc (-R) R) := by
    apply (integrableOn_Lp_of_measure_ne_top (ArealFree.W 0 (-c) x)
      (by norm_num) (band_finite R)).congr
    filter_upwards [(ArealFree.W_ae 0 (-c) x).filter_mono ae_restrict_le] with k hk
    rw [hk,zero_div,sub_zero]
  rw [T_apply,T_apply,map_smul,← C.integral_comp_comm h]
  congr 1
  apply integral_congr_ae
  filter_upwards [(lift_ae C x).filter_mono ae_restrict_le] with k hk
  rw [hk,map_smul]

theorem T_rate (R c : ℝ) (hz : TimesK z x) :
    HasDerivAt (fun t => T R t z) ((-Complex.I) • T R c x) c := by
  have h := (VolumeShift.boost_derivative hz (-c)).scomp c (hasDerivAt_id' c).neg
  have ht := VolumeFlow.compose (T R 0) h
  simp only [Function.comp_apply,neg_smul,one_smul,map_neg,map_smul,
    T_modulate,zero_sub,neg_neg] at ht
  simpa only [neg_smul] using ht

theorem T_fibre (R a b c : ℝ) (A : Model E) (hz : TimesK z x) (hw : TimesK x w) :
    HasDerivAt (fun t => T R c ((history A).U a t x))
      ((-Complex.I) • (A.P b (T R c ((history A).U a b x)) +
        A.C b (T R c ((history A).U a b z)) -
        (α : ℂ) • T R c ((history A).U a b w))) b := by
  have h := VolumeFlow.compose (T R c) (total_rate A a b hz hw)
  rw [map_smul,map_sub,map_add,← Complex.coe_smul,map_smul,T_lift,T_lift] at h
  exact h

theorem f_volume (A : Model E) (R a b c : ℝ) (hw : TimesK x w) :
    HasDerivAt (fun t => f A R a x b t) ((-Complex.I) • f A R a w b c) c := by
  have h := (T_rate R c (preserved A a b hw)).const_smul (Real.sqrt α : ℂ)
  rw [smul_comm] at h
  exact h

variable {A : Model E}

theorem g_volume (G : Factor A F) (R a b c : ℝ) (hz : TimesK z x) :
    HasDerivAt (fun t => g G R a z b t)
      ((-Complex.I) • G.B b (T R c ((history A).U a b x))) c := by
  have h := VolumeFlow.compose (G.B b) (T_rate R c (preserved A a b hz))
  rw [map_smul] at h
  exact h

theorem f_area (G : Factor A F) (R a b c : ℝ) (hz : TimesK z x) (hw : TimesK x w) :
    HasDerivAt (fun t => f A R a x t c)
      ((-Complex.I) • (A.P b (f A R a x b c) +
        (Real.sqrt α : ℂ) • ContinuousLinearMap.adjoint (G.B b) (g G R a z b c) -
        (α : ℂ) • f A R a w b c)) b := by
  have h := (T_fibre R a b c A hz hw).const_smul (Real.sqrt α : ℂ)
  refine h.congr_deriv ?_
  rw [f,f,g,G.square_apply,map_smul,smul_comm (Real.sqrt α : ℂ) (-Complex.I),
    smul_sub,smul_add,smul_comm (Real.sqrt α : ℂ) (α : ℂ)]

#print axioms T_lift
#print axioms T_rate
#print axioms T_fibre
#print axioms f_volume
#print axioms g_volume
#print axioms f_area

end ADM.Gowdy.VolumeChart
