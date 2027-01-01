import GowdyArealEnergyBase
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Strong continuity of unitary dilation in a Hilbert-valued L² space

On a compactly supported continuous representative, all nearby dilates
have support in one compact interval. Density and the norm bound then
give strong continuity on every section.
-/
noncomputable section
namespace ADM.Gowdy.ArealEnergy
open History MeasureTheory Real Filter Set
open scoped InnerProductSpace Topology ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 2700

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {a : ℝ}

private def scaling (ha : 0 < a) : Branch where
  src := univ
  dst := univ
  f p := a*p
  g p := p/a
  J _ := a
  ms := MeasurableSet.univ
  mf := measurable_const.mul measurable_id
  mj := measurable_const
  maps := fun _ _ => mem_univ _
  back := fun _ _ => mem_univ _
  left := fun p _ => mul_div_cancel_left₀ p ha.ne'
  right := fun p _ => mul_div_cancel₀ p ha.ne'
  dif := fun p _ => by simpa only [mul_one] using (hasDerivAt_id' p).const_mul a
  inv := (differentiable_id.div_const a).differentiableOn

def dilate (a : ℝ) : Kin E →L[ℂ] Kin E := if ha : 0 < a then (scaling ha).pull else 0

theorem scale_ae (ha : 0 < a) {P : ℝ → Prop} (h : ∀ᵐ p ∂volume, P p) :
    ∀ᵐ p ∂volume, P (a*p) :=
  ((scaling ha).ae h).mono fun p hp => hp (mem_univ p)

theorem dilate_ae (ha : 0 < a) (x : Kin E) :
    ⇑(dilate a x) =ᵐ[volume] fun p => (√a : ℂ) • x (a*p) := by
  rw [dilate, dif_pos ha]
  simpa only [Branch.raw, scaling, indicator_univ, abs_of_pos ha] using (scaling ha).pull_ae x

theorem dilate_norm (ha : 0 < a) (x : Kin E) : ‖dilate a x‖ = ‖x‖ := by
  rw [dilate, dif_pos ha, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Branch.pull_sq]
  exact (setIntegral_univ (f := fun p => ‖x p‖^2)).trans (integral_norm_sq x)

theorem dilate_bound (a : ℝ) (x : Kin E) : ‖dilate a x‖ ≤ ‖x‖ := by
  by_cases ha : 0 < a
  · exact (dilate_norm ha x).le
  simp [dilate, ha]

private def sectionAt (f : ℝ → E) (a p : ℝ) : E := (√a : ℂ) • f (a*p)

private theorem section_tendsto {f : ℝ → E} (hf : Continuous f) (hs : HasCompactSupport f)
    (ha : 0 < a) :
    Tendsto (fun b => ∫ p, ‖sectionAt f b p - sectionAt f a p‖^2) (𝓝 a) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf
  obtain ⟨B, hB⟩ := hs.isCompact.exists_bound_of_continuousOn
    (continuous_id (X := ℝ)).continuousOn
  let s := Icc (-(B / (a/2))) (B / (a/2))
  let D := √(a+1) * C
  have hi : Integrable (s.indicator (fun _ => (D+D)^2)) (volume : Measure ℝ) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by rw [Real.volume_Icc]; finiteness)
  have bound (b : ℝ) (hb : b ≤ a+1) (p : ℝ) : ‖sectionAt f b p‖ ≤ D := by
    rw [sectionAt, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul (sqrt_le_sqrt hb) (hC _) (norm_nonneg _) (sqrt_nonneg _)
  have vanish (b : ℝ) (hb : a/2 ≤ b) (p : ℝ) (hp : p ∉ s) : sectionAt f b p = 0 := by
    have hz : f (b*p) = 0 := by
      by_contra hh
      have hj : |b*p| ≤ B := by
        exact (Real.norm_eq_abs _).symm.trans_le (hB _ (subset_tsupport f hh))
      rw [abs_mul, abs_of_pos ((half_pos ha).trans_le hb)] at hj
      have hu : |p| ≤ B / (a/2) := by
        rw [le_div_iff₀ (half_pos ha), mul_comm]
        exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans hj
      exact hp (abs_le.mp hu)
    simp [sectionAt, hz]
  have hc (b : ℝ) : Continuous (fun p => ‖sectionAt f b p - sectionAt f a p‖^2) := by
    unfold sectionAt
    fun_prop
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun b p => ‖sectionAt f b p - sectionAt f a p‖^2)
    (f := fun _ => (0:ℝ)) (l := 𝓝 a) _
    (Eventually.of_forall fun b => (hc b).aestronglyMeasurable) (by
      filter_upwards [Ioo_mem_nhds (half_lt_self ha) (show a < a+1 by linarith)] with b hb
      refine ae_of_all _ fun p => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hp : p ∈ s
      · rw [indicator_of_mem hp]
        have hle := (norm_sub_le _ _).trans (add_le_add (bound b hb.2.le p)
          (bound a (by linarith) p))
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [indicator_of_notMem hp, vanish b hb.1.le p hp, vanish a (half_lt_self ha).le p hp]
      simp) hi (by
        refine ae_of_all _ fun p => ?_
        have hc' : Continuous (fun b => ‖sectionAt f b p - sectionAt f a p‖^2) := by
          unfold sectionAt
          fun_prop
        simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hc'.tendsto a)
  simpa only [integral_zero] using h

private theorem dilate_compact {f : ℝ → E} (hf : Continuous f) (hs : HasCompactSupport f)
    (ha : 0 < a) {x : Kin E} (hx : ⇑x =ᵐ[volume] f) :
    ContinuousAt (fun b => dilate b x) a := by
  have he (b : ℝ) (hb : 0 < b) : ⇑(dilate b x) =ᵐ[volume] sectionAt f b := by
    filter_upwards [dilate_ae hb x, scale_ae hb hx] with p hp h
    rw [hp, h]
    rfl
  have ht : Tendsto (fun b => ‖dilate b x - dilate a x‖^2) (𝓝 a) (𝓝 0) := by
    refine (section_tendsto hf hs ha).congr' ?_
    filter_upwards [lt_mem_nhds ha] with b hb
    rw [← integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (dilate b x) (dilate a x), he b hb, he a ha] with p hp h₁ h₂
    rw [hp, Pi.sub_apply, h₁, h₂]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sqrt_sq (norm_nonneg _), sqrt_zero] using ht.sqrt

theorem dilate_continuousAt (ha : 0 < a) (x : Kin E) :
    ContinuousAt (fun b => dilate b x) a := by
  have he : UniformEquicontinuous (fun b => ⇑(dilate (E := E) b)) := by
    refine LipschitzWith.uniformEquicontinuous _ 1 fun b =>
      LipschitzWith.of_dist_le_mul fun y z => ?_
    simpa only [dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul] using dilate_bound b (y-z)
  have hc := he.equicontinuous.isClosed_setOf_tendsto (l := 𝓝 a) (dilate a).continuous
  change x ∈ {y : Kin E | Tendsto (fun b => dilate b y) (𝓝 a) (𝓝 (dilate a y))}
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨f, hs, hb, hf, hm⟩ :=
    (Lp.memLp x).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε))
  refine ⟨hm.toLp f, dilate_compact hf hs ha hm.coeFn_toLp, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at h
  rw [dist_eq_norm, ← Lp.toLp_coeFn x (Lp.memLp x), ← MemLp.toLp_sub, Lp.norm_toLp]
  exact h.trans_lt (half_lt_self hε)

#print axioms dilate
#print axioms scale_ae
#print axioms dilate_ae
#print axioms dilate_norm
#print axioms dilate_bound
#print axioms dilate_continuousAt

end ADM.Gowdy.ArealEnergy
