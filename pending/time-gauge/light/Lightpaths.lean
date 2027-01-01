import Windowtime

/- **Matter in classical light, for all lights at once.** `wave f a` is the field of a classical light with the amplitudes `a k`, as it changes in time. For each `a` there is a law `N a` of the matter in this light. The state `N a t q` depends continuously on the light `a`, on the time `t` and on the first state `q`, all together (`joint`). It obeys Schrödinger's equation in its usual form (`path`). -/
namespace Lightpaths
open ContinuousLinearMap
open scoped InnerProductSpace
open Lightclock (turned)
open Lightforce (field felt)
open Inlight (Evolves)
open Bodycourse (Law law_apply)

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {h d : W →L[ℂ] W}

/-- The field of the classical light with the amplitudes `a` at the time `t`. -/
noncomputable def wave (f : κ → ℝ) (a : κ → ℂ) (t : ℝ) : ℝ := field (fun _ => 1) (turned f t a)

theorem wave_field (r : κ → ℝ) (z : κ → ℂ) (t : ℝ) : field r (turned f t z) = wave f (fun k => r k * z k) t := by
  rw [wave, field, field, felt, felt]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by simp only [turned, Complex.ofReal_one, one_mul]; ring

theorem wave_both (f : κ → ℝ) : Continuous fun p : (κ → ℂ) × ℝ => wave f p.1 p.2 := by
  unfold wave field felt turned OneTime.turn
  fun_prop

theorem wave_near (a b : κ → ℂ) (t : ℝ) : |wave f a t - wave f b t| ≤ 2 * ∑ k, ‖a k - b k‖ := by
  have e : wave f a t - wave f b t = 2 * (∑ k, OneTime.turn (-f k * t) * (a k - b k)).re := by
    rw [wave, wave, field, field, felt, felt, ← mul_sub, ← Complex.sub_re, ← Finset.sum_sub_distrib]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by simp only [turned, Complex.ofReal_one, one_mul]; ring
  rw [e, abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))) zero_le_two
  rw [norm_mul, OneTime.turn_norm, one_mul]

variable [CompleteSpace W]

/-- For each light there is the law of the matter in it. -/
theorem laws (cont : ∀ x, Continuous fun t => R t x) (sym : adjoint d = d) (f : κ → ℝ) : ∃ N : (κ → ℂ) → ℝ → W ≃ₗᵢ[ℂ] W, ∀ a, Evolves R (N a) fun t => wave f a t • d := by
  have each : ∀ a : κ → ℂ, ∃ N : ℝ → W ≃ₗᵢ[ℂ] W, Evolves R N fun t => wave f a t • d := fun a =>
    Lawstands.exists_law cont (fun t => by rw [← Complex.coe_smul, LinearIsometryEquiv.map_smulₛₗ, sym, Complex.conj_ofReal]) fun x =>
      ((wave_both f).comp (Continuous.prodMk_right a)).smul continuous_const
  exact ⟨fun a => (each a).choose, fun a => (each a).choose_spec⟩

/-- **Schrödinger's equation in its usual form.** -/
theorem path (law : Law R h) {N : ℝ → W ≃ₗᵢ[ℂ] W} {F : ℝ → ℝ} (hN : Evolves R N fun t => F t • d) (q : W) (t : ℝ) : HasDerivAt (fun t => N t q) (-Complex.I • (h (N t q) + F t • d (N t q))) t := by
  have a := law_apply law (hN.moves q t)
  simp only [LinearIsometryEquiv.apply_symm_apply, map_smul] at a
  refine a.congr_deriv ?_
  rw [smul_add]
  rfl

/-- **Two lights that are near each other do nearly the same to the matter.** -/
theorem near {N N' : ℝ → W ≃ₗᵢ[ℂ] W} {F F' : ℝ → ℝ} {D : ℝ} (start : ∀ v, R 0 v = v) (hN : Evolves R N fun t => F t • d) (hN' : Evolves R N' fun t => F' t • d) (le : ∀ t, |F t - F' t| ≤ D) (q : W) (t : ℝ) : ‖N t q - N' t q‖ ^ 2 ≤ 2 * (D * (‖d‖ * ‖q‖ ^ 2) * |t|) := by
  set φ : ℝ → ℂ := fun t => ⟪(R t).symm (N t q), (R t).symm (N' t q)⟫_ℂ with hφ
  have D0 : 0 ≤ D := (abs_nonneg _).trans (le 0)
  have der : ∀ t, HasDerivAt φ (Complex.I * ((F t - F' t : ℝ) : ℂ) * ⟪d (N t q), N' t q⟫_ℂ) t := fun t => by
    refine ((hN.moves q t).inner ℂ (hN'.moves q t)).congr_deriv ?_
    have s : ⟪N t q, (F' t • d) (N' t q)⟫_ℂ = ⟪(F' t • d) (N t q), N' t q⟫_ℂ := by rw [← hN'.sym t, adjoint_inner_right, hN'.sym t]
    rw [inner_smul_right, inner_smul_left, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, s, smul_apply, smul_apply, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_left, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast
    ring
  have small : ∀ t, ‖Complex.I * ((F t - F' t : ℝ) : ℂ) * ⟪d (N t q), N' t q⟫_ℂ‖ ≤ D * (‖d‖ * ‖q‖ ^ 2) := fun t => by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (le t) ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) D0
    have := d.le_opNorm (N t q)
    rw [LinearIsometryEquiv.norm_map] at this ⊢
    nlinarith [norm_nonneg q]
  have k := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (fun t _ => (der t).hasDerivWithinAt) (fun t _ => small t) convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  have z : φ 0 = ((‖q‖ ^ 2 : ℝ) : ℂ) := by
    rw [hφ]
    show ⟪(R 0).symm (N 0 q), (R 0).symm (N' 0 q)⟫_ℂ = _
    rw [LinearIsometryEquiv.inner_map_map, hN.start, hN'.start, start, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have e : φ t = ⟪N t q, N' t q⟫_ℂ := LinearIsometryEquiv.inner_map_map _ _ _
  have r := (Complex.abs_re_le_norm _).trans k
  rw [z, Complex.sub_re, Complex.ofReal_re, e, sub_zero, Real.norm_eq_abs] at r
  have := @norm_sub_sq ℂ _ _ _ _ (N t q) (N' t q)
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at this
  have r' := (abs_le.mp r).1
  have c : RCLike.re ⟪N t q, N' t q⟫_ℂ = (⟪N t q, N' t q⟫_ℂ).re := rfl
  rw [this, c]
  linarith

/-- **The state depends continuously on the light, on the first state and on the time**, all together. -/
theorem joint (cont : ∀ x, Continuous fun t => R t x) (start : ∀ v, R 0 v = v) {N : (κ → ℂ) → ℝ → W ≃ₗᵢ[ℂ] W} (hN : ∀ a, Evolves R (N a) fun t => wave f a t • d) : Continuous fun p : ((κ → ℂ) × W) × ℝ => N p.1.1 p.2 p.1.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨a, q⟩, t⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have b : ∀ p : ((κ → ℂ) × W) × ℝ, ‖N p.1.1 p.2 p.1.2 - N a t q‖ ≤ ‖p.1.2 - q‖ + √(2 * (2 * (∑ k, ‖p.1.1 k - a k‖) * (‖d‖ * ‖q‖ ^ 2) * |p.2|)) + ‖N a p.2 q - N a t q‖ := fun p => by
    have e : N p.1.1 p.2 p.1.2 - N a t q = (N p.1.1 p.2 p.1.2 - N p.1.1 p.2 q) + (N p.1.1 p.2 q - N a p.2 q) + (N a p.2 q - N a t q) := by abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) _)
    · rw [← map_sub, LinearIsometryEquiv.norm_map]
    · exact Real.le_sqrt_of_sq_le (near start (hN _) (hN a) (wave_near _ _) q p.2)
  refine squeeze_zero (fun _ => norm_nonneg _) b ?_
  have c1 : Continuous fun p : ((κ → ℂ) × W) × ℝ => N a p.2 q := (Lawstands.law_cont cont (hN a) q).comp continuous_snd
  have c : Continuous fun p : ((κ → ℂ) × W) × ℝ => ‖p.1.2 - q‖ + √(2 * (2 * (∑ k, ‖p.1.1 k - a k‖) * (‖d‖ * ‖q‖ ^ 2) * |p.2|)) + ‖N a p.2 q - N a t q‖ := by
    refine ((continuous_norm.comp (continuous_fst.snd.sub continuous_const)).add (Real.continuous_sqrt.comp ?_)).add (continuous_norm.comp (c1.sub continuous_const))
    fun_prop
  have := c.tendsto ((a, q), t)
  simpa using this

#print axioms wave_field
#print axioms wave_both
#print axioms wave_near
#print axioms laws
#print axioms path
#print axioms near
#print axioms joint
end Lightpaths
