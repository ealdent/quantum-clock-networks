import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- A curve that is damped by a wave of an expanding universe and pushed by something bounded
   comes to rest as the time η goes to zero from below. That is the late time of a universe that is driven by
   the energy of empty space. -/
namespace Reach
open Filter Topology Complex Set

/-- The wave of a field without mass in this universe, in units of its wave number. -/
noncomputable def u (η : ℝ) : ℂ := (1 - I * η) * exp (I * η)

theorem ne (η : ℝ) : (1 - I * η : ℂ) ≠ 0 := fun h => by
  have := congrArg re h
  simp at this

theorem u_ne (η : ℝ) : u η ≠ 0 := mul_ne_zero (ne η) (exp_ne_zero _)

theorem u_rate (η : ℝ) : HasDerivAt u (η / (1 - I * η) * u η) η := by
  have h1 : HasDerivAt (fun η : ℝ => I * (η : ℂ)) I η := by simpa using (ofRealCLM.hasDerivAt (x := η)).const_mul I
  have h2 := (h1.const_sub 1).mul h1.cexp
  refine h2.congr_deriv ?_
  have := ne η
  unfold u; field_simp; ring_nf; rw [I_sq]; ring

/-- **What changes at a bounded rate before η = 0 has a limit there.** -/
theorem bounded_rate {f f' : ℝ → ℂ} {a M : ℝ} (a0 : a < 0) (d : ∀ η ∈ Ioo a 0, HasDerivAt f (f' η) η) (b : ∀ η ∈ Ioo a 0, ‖f' η‖ ≤ M) :
    ∃ L, Tendsto f (𝓝[<] 0) (𝓝 L) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (b (a / 2) ⟨by linarith, by linarith⟩)
  have c : Cauchy (map f (𝓝[<] 0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε ε0 => ?_⟩
    have p : 0 < ε / (M + 1) := by positivity
    refine ⟨f '' Ioo (max a (-(ε / (M + 1)))) 0, image_mem_map (Ioo_mem_nhdsLT (max_lt a0 (by linarith))), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have ax := max_lt_iff.mp hx.1
    have ay := max_lt_iff.mp hy.1
    have h := (convex_Ioo a 0).norm_image_sub_le_of_norm_hasDerivWithin_le (fun η h => (d η h).hasDerivWithinAt) b ⟨ay.1, hy.2⟩ ⟨ax.1, hx.2⟩
    have near : ‖x - y‖ ≤ ε / (M + 1) := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.2, hy.2, ax.2, ay.2]
    rw [dist_eq_norm]
    calc _ ≤ M * ‖x - y‖ := h
      _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left near M0
      _ < (M + 1) * (ε / (M + 1)) := by nlinarith
      _ = ε := by field_simp
  exact cauchy_iff_exists_le_nhds.mp c

/-- **The same for a curve that a wave damps.** -/
theorem damped {y s : ℝ → ℂ} {a M : ℝ} (n : ℕ) (a0 : a < 0) (d : ∀ η ∈ Ioo a 0, HasDerivAt y (-(n * (η / (1 - I * η))) * y η + s η) η) (b : ∀ η ∈ Ioo a 0, ‖s η‖ ≤ M) :
    ∃ L, Tendsto y (𝓝[<] 0) (𝓝 L) := by
  have un : ∀ η ∈ Ioo a 0, ‖u η‖ ≤ 1 + |a| := fun η h => by
    have e : ‖exp (I * η)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I η
    unfold u; rw [norm_mul, e, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_of_neg h.2, abs_of_neg a0]; linarith [h.1]
  obtain ⟨L, hL⟩ := bounded_rate (f := fun η => u η ^ n * y η) (f' := fun η => u η ^ n * s η) (M := (1 + |a|) ^ n * M) a0
    (fun η h => by
      refine (((u_rate η).fun_pow n).mul (d η h)).congr_deriv ?_
      rcases n with _ | m
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring)
    (fun η h => by rw [norm_mul, norm_pow]; exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (un η h) n) (b η h) (norm_nonneg _) (by positivity))
  have cu : Tendsto (fun η => (u η ^ n)⁻¹) (𝓝[<] 0) (𝓝 ((u 0 ^ n)⁻¹)) :=
    ((((u_rate 0).continuousAt.pow n).inv₀ (pow_ne_zero n (u_ne 0))).tendsto).mono_left nhdsWithin_le_nhds
  refine ⟨_, (cu.mul hL).congr fun η => ?_⟩
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (u_ne η)), one_mul]

#print axioms u_rate
#print axioms bounded_rate
#print axioms damped
end Reach
