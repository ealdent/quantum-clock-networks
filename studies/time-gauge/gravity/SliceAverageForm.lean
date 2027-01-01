import SliceAverageBase

/-! # The signed correlation integral equals the actual shifted energy -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set MeasureTheory Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {c δ : ℝ}

theorem average_pair (hu : GroupLaw U) (L : ℂ →L[ℝ] ℝ) (v x : E) (δ : ℝ) :
    L ⟪v,orbitAverage U x δ⟫_ℂ = δ⁻¹ * ∫ s in (0:ℝ)..δ, L ⟪v,U s x⟫_ℂ := by
  let F : E →L[ℝ] ℝ := L.comp ((innerSL ℂ v).restrictScalars ℝ)
  change F (orbitAverage U x δ) = δ⁻¹ * ∫ s in (0:ℝ)..δ, F (U s x)
  rw [orbitAverage, map_smul, smul_eq_mul,
    F.intervalIntegral_comp_comm ((hu.avg_orbit_cont x).intervalIntegrable 0 δ)]

omit [CompleteSpace E] in
private theorem reflected (hu : GroupLaw U) (x : E) (δ s : ℝ) :
    (⟪U δ x, U s x⟫_ℂ).im = -(⟪x, U (δ-s) x⟫_ℂ).im := by
  have he : ⟪U s x, U δ x⟫_ℂ = ⟪x,U (δ-s) x⟫_ℂ := by
    rw [← hu.inner s x (U (δ-s) x), ← ContinuousLinearMap.mul_apply, ← hu.add, add_sub_cancel]
  rw [← he, ← inner_conj_symm (U s x) (U δ x), Complex.conj_im, neg_neg]

private theorem reflected_average (hu : GroupLaw U) (x : E) (δ : ℝ) :
    (⟪U δ x, orbitAverage U x δ⟫_ℂ).im =
      δ⁻¹ * (-(∫ s in (0:ℝ)..δ, (⟪x,U s x⟫_ℂ).im)) := by
  have he : (⟪U δ x, orbitAverage U x δ⟫_ℂ).im =
      δ⁻¹ * ∫ s in (0:ℝ)..δ, (⟪U δ x,U s x⟫_ℂ).im :=
    hu.average_pair Complex.imCLM (U δ x) x δ
  rw [he]
  simp_rw [hu.reflected x δ]
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun s => (⟪x,U s x⟫_ℂ).im),
    sub_self, sub_zero]

theorem avgForm_eq (hu : GroupLaw U) (x : E) (c δ : ℝ) :
    avgForm U c x δ = form U c (hu.avg x δ) := by
  have hi : (⟪x,orbitAverage U x δ⟫_ℂ).im =
      δ⁻¹ * ∫ s in (0:ℝ)..δ, (⟪x,U s x⟫_ℂ).im :=
    hu.average_pair Complex.imCLM x x δ
  rw [avgForm, form, ← hu.symmetric, hu.energy_avg_formula, hu.avg_val,
    ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
    inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re,
    neg_neg, inner_sub_left, Complex.sub_im, hu.reflected_average, hi]
  ring

theorem avgForm_nonneg (hu : GroupLaw U) (hl : Lower U c) (x : E) (δ : ℝ) :
    0 ≤ avgForm U c x δ := by
  rw [hu.avgForm_eq]
  exact sub_nonneg.mpr (hl _)

theorem avgForm_continuous (hu : GroupLaw U) (c δ : ℝ) :
    Continuous (fun x => avgForm U c x δ) := by
  simp_rw [hu.avgForm_eq, form, hu.avg_val]
  exact (Complex.continuous_re.comp
    ((hu.orbitAverage_continuous δ).inner (hu.energy_avg_continuous δ))).sub
    (continuous_const.mul ((hu.orbitAverage_continuous δ).norm.pow 2))

theorem avgForm_tendsto (hu : GroupLaw U) (c : ℝ) (x : ↥(domain U)) :
    Tendsto (avgForm U c x.val) (𝓝[>] 0) (𝓝 (form U c x)) := by
  have ha := orbitAverage_tendsto U hu.joint hu.zero x.val
  have he : avgForm U c x.val = fun δ => form U c (hu.avg x.val δ) :=
    funext (hu.avgForm_eq x.val c)
  rw [he]
  exact ((Complex.continuous_re.tendsto _).comp
    (ha.inner (𝕜 := ℂ) (hu.energy_avg_tendsto x))).sub (tendsto_const_nhds.mul (ha.norm.pow 2))

#print axioms avgForm_eq
#print axioms avgForm_nonneg
#print axioms avgForm_continuous
#print axioms avgForm_tendsto

end ADM.Slice.GroupLaw
