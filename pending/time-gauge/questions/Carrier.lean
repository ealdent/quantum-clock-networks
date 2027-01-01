import Blurred

/- The blurred reading of a solution of the equation without time. The packet has the wave length of the expanding universe. -/
namespace Carrier
open Set Complex Blurred
open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- The packet: the envelope `h` times the wave `exp (-i κ s)`. -/
noncomputable def packet (h : ℝ → ℝ) (κ : ℝ) (s : ℝ) : ℂ := h s * exp (-(I * κ * s))

/-- An envelope with the total weight one. -/
structure Envelope (h : ℝ → ℝ) (w : ℝ) : Prop where
  w0 : 0 < w
  cont : Continuous h
  pos : ∀ s, 0 ≤ h s
  one : ∫ s in (-w)..w, h s = 1

variable {h : ℝ → ℝ} {w κ : ℝ}

theorem Envelope.packet (e : Envelope h w) (κ : ℝ) : Packet (packet h κ) w where
  w0 := e.w0
  cont := by have := e.cont; unfold Carrier.packet; fun_prop
  some := by
    by_contra k; push_neg at k
    have : ∫ s in (-w)..w, h s = ∫ s in (-w)..w, (0 : ℝ) := intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le (by linarith [e.w0])] at hs
      have := k s hs
      unfold Carrier.packet at this
      exact_mod_cast (mul_eq_zero.mp this).resolve_right (exp_ne_zero _)
    rw [e.one, intervalIntegral.integral_zero] at this
    exact one_ne_zero this

/-- How much of the contracting part gets through. -/
noncomputable def leak (h : ℝ → ℝ) (w κ : ℝ) : ℂ := ∫ s in (-w)..w, (h s : ℂ) * exp (2 * (I * κ * s))

omit [CompleteSpace H] in
/-- A curve that nearly turns with the frequency `k` is, over a short stretch, nearly `exp (-i k s)` times its middle value. -/
theorem steady {γ z : ℝ → H} {k ε r : ℝ} (w0 : 0 < w) (d : ∀ v ∈ Icc (r - w) (r + w), HasDerivWithinAt γ (-(I * k) • γ v + z v) (Icc (r - w) (r + w)) v) (small : ∀ v ∈ Icc (r - w) (r + w), ‖z v‖ ≤ ε)
    {s : ℝ} (hs : s ∈ Icc (-w) w) : ‖exp (I * k * s) • γ (r + s) - γ r‖ ≤ ε * w := by
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans (small r ⟨by linarith, by linarith⟩)
  have maps : MapsTo (fun s => r + s) (Icc (-w) w) (Icc (r - w) (r + w)) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have de : ∀ s ∈ Icc (-w) w, HasDerivWithinAt (fun s : ℝ => exp (I * k * s) • γ (r + s)) (exp (I * k * s) • z (r + s)) (Icc (-w) w) s := fun s hs => by
    have a : HasDerivWithinAt (fun s => γ (r + s)) (-(I * k) • γ (r + s) + z (r + s)) (Icc (-w) w) s := by
      have := (d _ (maps hs)).scomp s (((hasDerivAt_id s).const_add r).hasDerivWithinAt (s := Icc (-w) w)) maps
      simpa using this
    have b : HasDerivWithinAt (fun s : ℝ => exp (I * k * s)) (exp (I * k * s) * (I * k)) (Icc (-w) w) s := by
      have := ((((hasDerivAt_id (s : ℂ)).const_mul (I * k)).cexp).comp_ofReal).hasDerivWithinAt (s := Icc (-w) w)
      simpa using this
    refine (b.smul a).congr_deriv ?_
    module
  have n : ∀ s : ℝ, ‖exp (I * k * s)‖ = 1 := fun s => by rw [show I * (k : ℂ) * s = ((k * s : ℝ) : ℂ) * I by push_cast; ring]; exact norm_exp_ofReal_mul_I _
  have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε) de (fun s hs => by rw [norm_smul, n, one_mul]; exact small _ (maps hs)) (convex_Icc _ _) (⟨by linarith, w0.le⟩ : (0 : ℝ) ∈ Icc (-w) w) hs
  simp only [ofReal_zero, mul_zero, exp_zero, one_smul, add_zero, sub_zero] at m
  exact m.trans (mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs, abs_le]; exact hs) ε0)

/-- **What the blurred reading shows.** Let `x` solve the equation without time, where `z` is what the energy of the rest does to `x`. Then twice the blurred reading is the expanding part `x + iy`, and of the
    contracting part `x - iy` only the fraction `leak`, up to an error that is as small as `z`. -/
theorem shows (e : Envelope h w) {x y z : ℝ → H} {ε r : ℝ} (cx : Continuous x) (cy : Continuous y) (d₁ : ∀ v ∈ Icc (r - w) (r + w), HasDerivWithinAt x ((κ : ℂ) • y v) (Icc (r - w) (r + w)) v)
    (d₂ : ∀ v ∈ Icc (r - w) (r + w), HasDerivWithinAt y (-((κ : ℂ) • (x v + z v))) (Icc (r - w) (r + w)) v) (small : ∀ v ∈ Icc (r - w) (r + w), ‖z v‖ ≤ ε) :
    ‖(2 : ℂ) • (dial H (e.packet κ)).get r ⟨x, cx⟩ - (x r + I • y r) - leak h w κ • (x r - I • y r)‖ ≤ 2 * (|κ| * ε * w) := by
  have w0 := e.w0
  have ch := e.cont
  have i : (I * I : ℂ) = -1 := I_mul_I
  have sm : ∀ v ∈ Icc (r - w) (r + w), ‖(κ : ℂ) • z v‖ ≤ |κ| * ε := fun v hv => by
    rw [norm_smul, norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (small v hv) (abs_nonneg _)
  have G := fun s hs => steady (γ := fun v => x v + I • y v) (z := fun v => -I • (κ : ℂ) • z v) (k := κ) (ε := |κ| * ε) w0 (fun v hv => ((d₁ v hv).add ((d₂ v hv).const_smul I)).congr_deriv (by
    match_scalars <;> first | ring1 | linear_combination (κ : ℂ) * i)) (fun v hv => by rw [norm_smul, norm_neg, norm_I, one_mul]; exact sm v hv) (s := s) hs
  have B := fun s hs => steady (γ := fun v => x v - I • y v) (z := fun v => I • (κ : ℂ) • z v) (k := -κ) (ε := |κ| * ε) w0 (fun v hv => ((d₁ v hv).sub ((d₂ v hv).const_smul I)).congr_deriv (by
    push_cast
    match_scalars <;> first | ring1 | linear_combination (κ : ℂ) * i)) (fun v hv => by rw [norm_smul, norm_I, one_mul]; exact sm v hv) (s := s) hs
  have get : (2 : ℂ) • (dial H (e.packet κ)).get r ⟨x, cx⟩ = ∫ s in (-w)..w, (h s : ℂ) • (exp (I * κ * s) • (x (r + s) + I • y (r + s)) + exp (2 * (I * κ * s)) • exp (I * (-κ : ℝ) * s) • (x (r + s) - I • y (r + s))) := by
    change (2 : ℂ) • (∫ s in (-w)..w, conj (packet h κ s) • x (r + s)) = _
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have c : conj (packet h κ s) = h s * exp (I * κ * s) := by
      unfold packet; rw [map_mul, conj_ofReal, ← exp_conj]; congr 2; simp
    have q : exp (2 * (I * κ * s)) * exp (I * (-κ : ℝ) * s) = exp (I * κ * s) := by rw [← exp_add]; congr 1; push_cast; ring
    rw [c, smul_smul (exp (2 * (I * κ * s))), q]
    module
  have one : ∀ a b : H, a + leak h w κ • b = ∫ s in (-w)..w, (h s : ℂ) • (a + exp (2 * (I * κ * s)) • b) := fun a b => by
    simp only [smul_add, smul_smul]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_ofReal, e.one, ofReal_one, one_smul]
    rfl
  rw [sub_sub, one, get, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have total : ∫ s in (-w)..w, h s * (2 * (|κ| * ε * w)) = 2 * (|κ| * ε * w) := by rw [intervalIntegral.integral_mul_const, e.one, one_mul]
  rw [← total]
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (Filter.Eventually.of_forall fun s hs => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hs' := Ioc_subset_Icc_self hs
  have n : ‖exp (2 * (I * κ * s))‖ = 1 := by rw [show 2 * (I * (κ : ℂ) * s) = ((2 * κ * s : ℝ) : ℂ) * I by push_cast; ring]; exact norm_exp_ofReal_mul_I _
  rw [← smul_sub, norm_smul, norm_real, Real.norm_of_nonneg (e.pos s)]
  refine mul_le_mul_of_nonneg_left ?_ (e.pos s)
  calc _ = ‖(exp (I * κ * s) • (x (r + s) + I • y (r + s)) - (x r + I • y r)) + exp (2 * (I * κ * s)) • (exp (I * (-κ : ℝ) * s) • (x (r + s) - I • y (r + s)) - (x r - I • y r))‖ := by congr 1; module
    _ ≤ |κ| * ε * w + |κ| * ε * w := (norm_add_le _ _).trans (add_le_add (G s hs') (by rw [norm_smul, n, one_mul]; exact B s hs'))
    _ = _ := by ring

#print axioms Envelope.packet
#print axioms steady
#print axioms shows
end Carrier
