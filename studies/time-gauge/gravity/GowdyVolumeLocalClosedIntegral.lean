import GowdyVolumeLocalClosedBase

/-! # Continuity of local increments for L² data

A continuous coefficient field is bounded on each compact interval.
Cauchy–Schwarz against the scalar indicator controls the integral in
terms of the global Hilbert norm. No uniform bound on the real line or
separability of the fibres enters.
-/
noncomputable section
namespace ADM.Gowdy.VolumeLocalClosed
open Filter Set MeasureTheory History
open scoped ENNReal
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

omit [InnerProductSpace ℂ S] in
private theorem integrated_norm {s : Set ℝ} (hs : MeasurableSet s) (hf : volume s ≠ ⊤)
    (X : Kin S) :
    (∫ t in s, ‖X t‖) ≤ ‖indicatorConstLp 2 hs hf (1:ℝ)‖ * ‖X‖ := by
  let V : Kin ℝ := (Lp.memLp X).norm.toLp _
  have he : ⇑V =ᵐ[volume] (fun t => ‖X t‖) := (Lp.memLp X).norm.coeFn_toLp
  have hn : ‖V‖ ≤ ‖X‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he] with t ht
    rw [ht,norm_norm]
  have ht : (∫ t in s, ‖X t‖) = ∫ t in s, V t :=
    integral_congr_ae (he.symm.filter_mono ae_restrict_le)
  have hh : ⟪indicatorConstLp 2 hs hf (1:ℝ),V⟫_ℝ = ∫ t in s, V t := by
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral]
    simp
  rw [ht,← hh]
  refine (le_abs_self _).trans (?_ : |⟪indicatorConstLp 2 hs hf (1:ℝ),V⟫_ℝ| ≤ _)
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

variable {B : ℝ → S →L[ℂ] E}

private theorem compact_bound (hB : Continuous B) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ uIcc a b, ∀ v : S, ‖B t v‖ ≤ M * ‖v‖ := by
  obtain ⟨M,hM⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hB.continuousOn
  exact ⟨|M|,abs_nonneg _,fun t ht v => ((B t).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hM t ht).trans (le_abs_self M)) (norm_nonneg _))⟩

theorem local_integrable (hB : Continuous B) (X : Kin S) (a b : ℝ) :
    IntervalIntegrable (fun t => B t (X t)) volume a b := by
  obtain ⟨M,_,hM⟩ := compact_bound hB a b
  have hi : IntegrableOn (⇑X) (uIcc a b) :=
    integrableOn_Lp_of_measure_ne_top X (by norm_num) isCompact_uIcc.measure_lt_top.ne
  have hm : StronglyMeasurable (fun t => B t (X t)) :=
    (show Continuous (fun p : ℝ × S => B p.1 p.2) from
      (hB.comp continuous_fst).clm_apply continuous_snd).comp_stronglyMeasurable
        (stronglyMeasurable_id.prodMk (Lp.stronglyMeasurable X))
  apply IntegrableOn.intervalIntegrable
  refine (hi.norm.const_mul M).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIcc] with t ht
  exact hM t ht _

theorem interval_bound (hB : Continuous B) (a b : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ X : Kin S, ‖∫ t in a..b, B t (X t)‖ ≤ D * ‖X‖ := by
  obtain ⟨M,hM,hb⟩ := compact_bound hB a b
  have hf : volume (uIoc a b) ≠ ⊤ :=
    ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne
  refine ⟨M * ‖indicatorConstLp 2 measurableSet_uIoc hf (1:ℝ)‖,by positivity,fun X => ?_⟩
  have hi := (local_integrable hB X a b).norm.def'
  have hj := (integrableOn_Lp_of_measure_ne_top X (by norm_num) hf).norm.const_mul M
  have he := setIntegral_mono_on hi hj measurableSet_uIoc
    (fun t ht => hb t (uIoc_subset_uIcc ht) (X t))
  rw [integral_const_mul] at he
  rw [mul_assoc]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (he.trans (mul_le_mul_of_nonneg_left (integrated_norm measurableSet_uIoc hf X) hM))

theorem interval_continuous (hB : Continuous B) (a b : ℝ) :
    Continuous (fun X : Kin S => ∫ t in a..b, B t (X t)) := by
  obtain ⟨D,hD,hd⟩ := interval_bound hB a b
  apply LipschitzWith.continuous (K := ⟨D,hD⟩)
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [dist_eq_norm,dist_eq_norm,← intervalIntegral.integral_sub
    (local_integrable hB X a b) (local_integrable hB Y a b)]
  refine le_trans (le_of_eq (congrArg norm ?_)) (hd (X-Y))
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Lp.coeFn_sub X Y] with t ht _
  rw [ht,Pi.sub_apply,map_sub]

#print axioms local_integrable
#print axioms interval_bound
#print axioms interval_continuous

end ADM.Gowdy.VolumeLocalClosed
