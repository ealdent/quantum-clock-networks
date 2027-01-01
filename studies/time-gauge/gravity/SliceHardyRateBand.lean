import SliceHardyRateError

/-! # A finite Fourier band suffices, with a strict gap from zero -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Shift Pair
open scoped Topology ContDiff InnerProductSpace BoundedContinuousFunction
open Quantum.TorusAtlas (Atlas)
open Quantum.Motion (Launch)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {s c a T ε p t r : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

private def high (n : ℕ) (g : H) : H :=
  ((Lp.memLp g).indicator (measurableSet_Icc (a := -(n:ℝ)) (b := (n:ℝ))).compl).toLp _

private theorem high_ae (n : ℕ) (g : H) :
    ⇑(high n g) =ᵐ[volume] (Icc (-(n:ℝ)) (n:ℝ))ᶜ.indicator (⇑g) :=
  MemLp.coeFn_toLp _

private theorem high_tendsto (g : H) : Tendsto (fun n => high n g) atTop (𝓝 0) := by
  have hsq (n : ℕ) :
      ‖high n g‖^2 = (∫ r in (Icc (-(n:ℝ)) (n:ℝ))ᶜ, ⟪g r,g r⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,
      ← integral_indicator measurableSet_Icc.compl]
    apply congrArg Complex.re
    apply integral_congr_ae
    filter_upwards [high_ae n g] with r hr
    by_cases h : r ∈ (Icc (-(n:ℝ)) (n:ℝ))ᶜ
    · rw [hr,indicator_of_mem h,indicator_of_mem h]
    · rw [hr,indicator_of_notMem h,indicator_of_notMem h,inner_zero_left]
  have ha : Antitone (fun n : ℕ => (Icc (-(n:ℝ)) (n:ℝ))ᶜ) :=
    fun _ _ h => compl_subset_compl.mpr
      (Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h))
  have he : (⋂ n : ℕ, (Icc (-(n:ℝ)) (n:ℝ))ᶜ) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨n,hn⟩ := exists_nat_gt |r|
    exact (mem_iInter.mp hr n) (abs_le.mp hn.le)
  have h := tendsto_setIntegral_of_antitone (fun _ => measurableSet_Icc.compl) ha
    ⟨0,(L2.integrable_inner (𝕜 := ℂ) g g).integrableOn⟩
  rw [he,setIntegral_empty] at h
  have hh : Tendsto (fun n => ‖high n g‖^2) atTop (𝓝 0) := by
    simp_rw [hsq]
    exact Complex.continuous_re.continuousAt.tendsto.comp h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hh.sqrt

private theorem band_approx {ξ : H} (hn : ‖ξ‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (y : H), ‖y‖ = 1 ∧ ‖y - ξ‖ < δ ∧
      ∀ᵐ r : ℝ ∂volume, r ∉ Icc (-(N:ℝ)) (N:ℝ) → Gowdy.Weyl.fourier y r = 0 := by
  let g := Gowdy.Weyl.fourier ξ
  let x : ℕ → H := fun n => Gowdy.Weyl.fourier.symm (g - high n g)
  have hx : Tendsto x atTop (𝓝 ξ) := by
    have h := (Gowdy.Weyl.fourier.symm.continuous.tendsto _).comp
      ((tendsto_const_nhds (x := g)).sub (high_tendsto g))
    rw [sub_zero] at h
    simpa only [g,LinearIsometryEquiv.symm_apply_apply] using h
  have hu := hx.norm
  rw [hn] at hu
  have hm : Tendsto (fun n => (‖x n‖ : ℂ)⁻¹ • x n) atTop (𝓝 ξ) := by
    have h := (hu.ofReal.inv₀ (by simp)).smul hx
    simpa only [Complex.ofReal_one,inv_one,one_smul] using h
  obtain ⟨N,hN,hp⟩ := ((hm.eventually (Metric.ball_mem_nhds ξ hδ)).and
    (hu.eventually (lt_mem_nhds zero_lt_one))).exists
  refine ⟨N,_,?_,(show ‖_ - ξ‖ < δ by simpa only [Metric.mem_ball,dist_eq_norm] using hN),?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hp.ne']
  · rw [map_smul]
    have hfg : Gowdy.Weyl.fourier (x N) = g - high N g :=
      LinearIsometryEquiv.apply_symm_apply _ _
    rw [hfg]
    filter_upwards [Lp.coeFn_smul (‖x N‖ : ℂ)⁻¹ (g - high N g),
      Lp.coeFn_sub g (high N g),high_ae N g] with r hs hu' hh hr
    rw [hs,Pi.smul_apply,hu',Pi.sub_apply,hh,indicator_of_mem (mem_compl hr),sub_self,smul_zero]

/-- Strictly positive, finite energy interval in the Fourier convention of `fourier_flow`. -/
def InBand (N : ℕ) (ψ : Space) : Prop :=
  ∀ᵐ r : ℝ ∂volume, r ∉ Icc 1 (2*(N:ℝ)+1) → Gowdy.Weyl.fourier (embed ψ) r = 0

theorem InBand.flow {N : ℕ} {ψ : Space} (h : InBand N ψ) (t : ℝ) :
    InBand N (Hardy.flow t ψ) := by
  filter_upwards [h,fourier_flow t ψ] with r hr he hr'
  rw [he,hr hr',mul_zero]

/-- One finite band reproduces every bounded multiplication expectation
up to the requested fraction of the operator norm. -/
theorem exists_band {ξ : H} (hn : ‖ξ‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (ψ : Space), ‖ψ‖ = 1 ∧ InBand N ψ ∧
      ∀ (A : Op H) (f : ℝ → ℂ), (∀ x : H, ⇑(A x) =ᵐ[volume] fun r => f r * x r) →
        ‖⟪embed ψ,A (embed ψ)⟫_ℂ - ⟪ξ,A ξ⟫_ℂ‖ ≤ δ * ‖A‖ := by
  obtain ⟨N,y,hy,hd,hg⟩ := band_approx hn (half_pos hδ)
  let a := (N:ℝ)+1
  let z := Gowdy.Weyl.W 0 a y
  have hb : ∀ᵐ r : ℝ ∂volume,
      r ∉ Icc 1 (2*(N:ℝ)+1) → Gowdy.Weyl.fourier z r = 0 := by
    unfold z
    rw [Gowdy.Weyl.fourier_W,neg_zero]
    filter_upwards [Gowdy.Weyl.W_ae a 0 (Gowdy.Weyl.fourier y),
      (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hg] with r hw hr hr'
    have he : r - a ∉ Icc (-(N:ℝ)) (N:ℝ) := by
      intro h
      unfold a at h
      exact hr' ⟨by linarith only [h.1],by linarith only [h.2]⟩
    rw [hw,Gowdy.Weyl.action,hr he,mul_zero]
  have hz : z ∈ positive := by
    rw [mem_iff]
    filter_upwards [hb] with r hr hr'
    exact hr (fun h => (hr'.trans zero_lt_one).not_ge h.1)
  refine ⟨N,⟨z,hz⟩,(Gowdy.Weyl.W 0 a).norm_map y |>.trans hy,hb,?_⟩
  intro A f ha
  change ‖⟪Gowdy.Weyl.W 0 a y,A (Gowdy.Weyl.W 0 a y)⟫_ℂ - ⟪ξ,A ξ⟫_ℂ‖ ≤ _
  rw [boost_matrix ha,show ⟪y,A y⟫_ℂ - ⟪ξ,A ξ⟫_ℂ = ⟪y-ξ,A y⟫_ℂ + ⟪ξ,A (y-ξ)⟫_ℂ by
    rw [map_sub,inner_sub_left,inner_sub_right]; abel]
  have h₁ := (norm_inner_le_norm (𝕜 := ℂ) (y-ξ) (A y)).trans
    (mul_le_mul_of_nonneg_left (A.unit_le_opNorm y hy.le) (norm_nonneg _))
  have h₂ := norm_inner_le_norm (𝕜 := ℂ) ξ (A (y-ξ))
  rw [hn,one_mul] at h₂
  refine (norm_add_le _ _).trans ((add_le_add h₁ (h₂.trans (A.le_opNorm _))).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_right hd.le (norm_nonneg A)]

#print axioms InBand.flow
#print axioms exists_band

end ADM.Slice.Hardy
