import GowdyWeylProjective

/-! # Dilation and quadratic multiplication on all of L² -/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open UV

def lower (a k : ℝ) : Step := ⟨a,0,k*a,1/a⟩

theorem lower_det {a : ℝ} (ha : a ≠ 0) (k : ℝ) : (lower a k).det = 1 := by
  simp [lower,Step.det,ha]

def transformed (a k : ℝ) (f : H) (x : ℝ) : ℂ :=
  ((Real.sqrt |a|)⁻¹ : ℝ) * phase (k*x^2/2) * f (x/a)

private theorem div_ae {a : ℝ} (ha : a ≠ 0) {f g : ℝ → ℂ} (he : f =ᵐ[volume] g) :
    (fun x => f (x/a)) =ᵐ[volume] fun x => g (x/a) := by
  have hp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero ha)
  simpa only [smul_eq_mul,Function.comp_def,div_eq_inv_mul] using hp.ae_eq_comp he

private theorem transformed_norm {a : ℝ} (k : ℝ) (f : H) (x : ℝ) :
    ‖transformed a k f x‖^2 = |a|⁻¹ * ‖f (x/a)‖^2 := by
  rw [transformed,norm_mul,norm_mul,phase_norm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt (abs_nonneg _)]

private theorem transformed_mem {a : ℝ} (ha : a ≠ 0) (k : ℝ) (f : H) :
    MemLp (transformed a k f) 2 volume := by
  have hc : Measurable (transformed a k f) := by
    have hf := (Lp.stronglyMeasurable f).measurable
    unfold transformed phase
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simp only [transformed_norm]
  exact ((integrable_comp_div_iff (fun x => ‖f x‖^2) ha).mpr
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f))).const_mul _

private def result {a : ℝ} (ha : a ≠ 0) (k : ℝ) (f : H) :=
  (transformed_mem ha k f).toLp _

private theorem result_ae {a : ℝ} (ha : a ≠ 0) (k : ℝ) (f : H) :
    ⇑(result ha k f) =ᵐ[volume] transformed a k f := (transformed_mem ha k f).coeFn_toLp

private theorem norm_integral (f : H) : ‖f‖^2 = ∫ x, ‖f x‖^2 := by
  have he : ((‖f‖:ℂ))^2 = ⟪f,f⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
  rw [L2.inner_def] at he
  simp only [RCLike.inner_apply',Complex.conj_mul',← Complex.ofReal_pow,
    integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

private def lowerMap {a : ℝ} (ha : a ≠ 0) (k : ℝ) : H →ₗᵢ[ℂ] H where
  toFun := result ha k
  map_add' f g := by
    apply Lp.ext
    filter_upwards [result_ae ha k (f+g),div_ae ha (Lp.coeFn_add f g),
      Lp.coeFn_add (result ha k f) (result ha k g),result_ae ha k f,result_ae ha k g]
      with x hx hy hz hf hg
    simp only [hx,hz,Pi.add_apply,hf,hg,transformed,hy,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [result_ae ha k (c • f),div_ae ha (Lp.coeFn_smul c f),
      Lp.coeFn_smul c (result ha k f),result_ae ha k f] with x hx hy hz hf
    simp only [RingHom.id_apply,hx,hz,Pi.smul_apply,hf,transformed,hy,smul_eq_mul]
    ring
  norm_map' f := by
    change ‖result ha k f‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_integral,norm_integral]
    calc
      _ = ∫ x : ℝ, |a|⁻¹ * ‖f (x/a)‖^2 := by
        apply integral_congr_ae
        filter_upwards [result_ae ha k f] with x hx
        rw [hx,transformed_norm]
      _ = _ := by
        rw [integral_const_mul,Measure.integral_comp_div (fun x => ‖f x‖^2),smul_eq_mul,
          ← mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr ha),one_mul]

private theorem cancel_lower {a : ℝ} (ha : a ≠ 0) (k : ℝ) (f : H) :
    lowerMap ha k (result (inv_ne_zero ha) (-k*a^2) f) = f := by
  change result ha k _ = f
  apply Lp.ext
  filter_upwards [result_ae ha k (result (inv_ne_zero ha) (-k*a^2) f),
    div_ae ha (result_ae (inv_ne_zero ha) (-k*a^2) f)] with x hx hy
  have hs : (Real.sqrt |a|)⁻¹ * (Real.sqrt |a⁻¹|)⁻¹ = 1 := by
    rw [abs_inv,Real.sqrt_inv,inv_inv,inv_mul_cancel₀ (Real.sqrt_pos.mpr (abs_pos.mpr ha)).ne']
  have he : k*x^2/2 + -k*a^2*(x/a)^2/2 = 0 := by field_simp; ring
  simp only [hx,transformed,hy,div_inv_eq_mul,div_mul_cancel₀ _ ha]
  rw [← mul_assoc,mul_mul_mul_comm,← Complex.ofReal_mul,hs,← phase_add,he,
    phase_zero,Complex.ofReal_one,one_mul,one_mul]

/-- Dilation by a nonzero real factor, followed by a quadratic phase. -/
def lowerU {a : ℝ} (ha : a ≠ 0) (k : ℝ) : Unitary :=
  LinearIsometryEquiv.ofSurjective (lowerMap ha k) (fun f => ⟨_,cancel_lower ha k f⟩)

theorem lowerU_ae {a : ℝ} (ha : a ≠ 0) (k : ℝ) (f : H) :
    ⇑(lowerU ha k f) =ᵐ[volume] transformed a k f := result_ae ha k f

theorem lowerU_implements {a : ℝ} (ha : a ≠ 0) (k : ℝ) :
    Implements (lower a k) (lowerU ha k) := by
  intro q p f
  apply Lp.ext
  simp only [lower,Step.top,Step.bot,zero_mul,add_zero]
  filter_upwards [lowerU_ae ha k (W q p f),div_ae ha (W_ae q p f),
    W_ae (a*q) (k*a*q+1/a*p) (lowerU ha k f),
    shift_ae (a*q) (lowerU_ae ha k f)] with x hx hy hz hw
  simp only [hx,hz,transformed,action,hy,hw]
  have he : k*x^2/2 + p*(x/a-q/2) =
      (k*a*q+1/a*p)*(x-a*q/2) + k*(x-a*q)^2/2 := by field_simp; ring
  have hr := congrArg phase he
  rw [phase_add,phase_add] at hr
  rw [show (x-a*q)/a = x/a-q by field_simp]
  linear_combination ((Real.sqrt |a|)⁻¹:ℝ) * f (x/a-q) * hr

#print axioms lowerU_ae
#print axioms lowerU_implements
end ADM.Gowdy.Weyl
