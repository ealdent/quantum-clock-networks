import GowdyVolumeLocalClosedBase

/-! # Integration of the translation orbit in L²

On any bounded interval of translations the paired kernel is integrable
by the two square norms. This allows Fubini without choosing one
exceptional set valid for every translate.
-/

noncomputable section
namespace ADM.Gowdy.VolumeAdvect
open Filter Set MeasureTheory History
open VolumeLocalClosed (HasLocal)
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {x z : Kin E} {a b : ℝ}

omit [CompleteSpace E] in
theorem shift_cont (z : Kin E) : Continuous (fun r => shift r z) :=
  shift_joint.comp (continuous_id.prodMk continuous_const)

omit [CompleteSpace E] in
private theorem kernel_mem (y z : Kin E) (a b : ℝ) :
    Integrable (Function.uncurry (fun r p : ℝ => ⟪y p, z (p-r)⟫_ℂ))
      ((volume.restrict (Ioc a b)).prod volume) := by
  have hy := (memLp_two_iff_integrable_sq_norm (Lp.memLp y).1).mp (Lp.memLp y)
  have hz := (memLp_two_iff_integrable_sq_norm (Lp.memLp z).1).mp (Lp.memLp z)
  let F (r p : ℝ) := ‖y p‖^2 + ‖z (p-r)‖^2
  have hm : Measurable (Function.uncurry F) :=
    (((Lp.stronglyMeasurable y).comp_measurable measurable_snd).norm.measurable.pow_const 2).add
      (((Lp.stronglyMeasurable z).comp_measurable
        (measurable_snd.sub measurable_fst)).norm.measurable.pow_const 2)
  have hi (r : ℝ) : Integrable (F r) := hy.add (hz.comp_sub_right r)
  have hf : Integrable (Function.uncurry F) ((volume.restrict (Ioc a b)).prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hi, ?_⟩
    have hu : Integrable (fun _ : ℝ => (∫ p : ℝ, ‖y p‖^2) + (∫ p : ℝ, ‖z p‖^2))
        (volume.restrict (Ioc a b)) := integrable_const _
    refine hu.congr (Eventually.of_forall fun r => ?_)
    change _ = ∫ p : ℝ, ‖F r p‖
    have he : (∫ p : ℝ, ‖F r p‖) = ∫ p : ℝ, F r p :=
      integral_congr_ae (Eventually.of_forall fun _ => Real.norm_of_nonneg
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    rw [he, show (∫ p : ℝ, F r p) = _ from integral_add hy (hz.comp_sub_right r),
      integral_sub_right_eq_self (fun p => ‖z p‖^2)]
  have hk : StronglyMeasurable (Function.uncurry (fun r p : ℝ => ⟪y p, z (p-r)⟫_ℂ)) :=
    ((Lp.stronglyMeasurable y).comp_measurable measurable_snd).inner
      ((Lp.stronglyMeasurable z).comp_measurable (measurable_snd.sub measurable_fst))
  refine hf.mono' hk.aestronglyMeasurable (Eventually.of_forall fun ⟨r,p⟩ => ?_)
  change ‖⟪y p,z (p-r)⟫_ℂ‖ ≤ ‖y p‖^2 + ‖z (p-r)‖^2
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith only [sq_nonneg (‖y p‖-‖z (p-r)‖), sq_nonneg ‖y p‖, sq_nonneg ‖z (p-r)‖]

theorem paired_integral (y z : Kin E) (hab : a ≤ b) :
    ⟪y, ∫ r in a..b, shift r z⟫_ℂ = ∫ p : ℝ, ∫ r in Ioc a b, ⟪y p,z (p-r)⟫_ℂ := by
  rw [intervalIntegral.integral_of_le hab, ← integral_inner (𝕜 := ℂ)
    ((shift_cont z).integrableOn_Icc.mono_set Ioc_subset_Icc_self) y,
    ← integral_integral_swap (kernel_mem y z a b)]
  exact integral_congr_ae (Eventually.of_forall fun r => by
    dsimp only
    rw [L2.inner_def]
    exact integral_congr_ae ((shift_ae r z).mono fun p hp => by dsimp only; rw [hp]))

#print axioms shift_cont
#print axioms paired_integral

end ADM.Gowdy.VolumeAdvect
