import GowdyBeamCenter

/-! # Reading second moments from weak Weyl displacements -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


theorem cosine_error (x : ℝ) : |gap x - x^2/2| ≤ |x|^4 := by
  rw [show gap x - x^2/2 = -(Real.cos x - (1-x^2/2)) by unfold gap; ring,abs_neg]
  by_cases hx : |x| ≤ 1
  · exact (Real.cos_bound hx).trans (mul_le_of_le_one_right (by positivity) (by norm_num))
  have h : 1 ≤ |x| := (not_le.mp hx).le
  have he : x^2 ≤ |x|^4 := by
    rw [←sq_abs x]
    exact pow_le_pow_right₀ h (by decide)
  rw [abs_of_nonneg (sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos)]
  linarith [Real.cos_le_one x,sq_nonneg x]

theorem scaled_error (x k : ℝ) (hk : 0 < k) :
    |k^2 * gap (x/k) - x^2/2| ≤ |x|^4 / k^2 := by
  have he : k^2 * gap (x/k) - x^2/2 = k^2 * (gap (x/k)-(x/k)^2/2) := by
    field_simp
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (cosine_error _) (sq_nonneg k)).trans ?_
  rw [abs_div,abs_of_pos hk]
  exact le_of_eq (by field_simp)

theorem averaged_error {f : ℝ → ℝ} (hf : Continuous f) (k : ℝ) (hk : 0 < k)
    (C : ℝ) (hb : ∀ x ∈ Set.Icc 0 circumference, |f x| ≤ C) :
    |k^2 * averageR (fun x => gap (f x/k)) - averageR (fun x => f x^2/2)| ≤
      C^4 / k^2 := by
  let v := fun x => k^2 * gap (f x/k)
  let u := fun x => f x^2/2
  have hv : Continuous v := by unfold v gap; fun_prop
  have hu : Continuous u := by unfold u; fun_prop
  have hp := circumference_pos
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=circumference)
    (f:=fun x => v x - u x) (C:=C^4/k^2) (by
      intro x hx
      have hx' : x ∈ Set.Icc 0 circumference := by
        simpa only [Set.uIcc_of_le hp.le] using (Set.uIoc_subset_uIcc hx)
      rw [Real.norm_eq_abs]
      exact (scaled_error (f x) k hk).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb x hx') 4) (sq_nonneg k)))
  rw [intervalIntegral.integral_sub (hv.intervalIntegrable _ _) (hu.intervalIntegrable _ _),
    Real.norm_eq_abs,sub_zero,abs_of_pos hp] at h
  unfold v u at h
  rw [intervalIntegral.integral_const_mul] at h
  unfold averageR
  rw [←mul_div_assoc,←sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact h

def quadratic (h : ℝ) (i : ℕ) (v : Label) (x : fixed) : ℝ :=
  wave h^2 * (2*click (Local i (smallProbe h i v)) x)

variable {A : ℝ}

theorem second_moment (ha : 0 < A) (t : Time) (i : ℝ → ℕ) (v : ℝ → Label)
    (f : ℝ → ℝ → ℝ) (hf : ∀ h, Continuous (f h))
    (he : ∀ h, 0 < h → ∀ θ, probePhase (idx h) (extent A h) t (i h) (smallProbe h (i h) (v h)) θ =
      f h θ / wave h)
    (hi : ∀ h, freq (i h) ≤ wave h)
    {D : ℝ} (hv : ∀ h, Real.sqrt (size (v h)) ≤ D)
    {C : ℝ} (hb : ∀ᶠ h in small, ∀ x ∈ Set.Icc 0 circumference, |f h x| ≤ C) :
    Tendsto (fun h => quadratic h (i h) (v h) (ψ A h t) - averageR (fun x => f h x^2/2))
      small (𝓝 0) := by
  let m := fun h => averageR (fun x => gap (f h x / wave h))
  have h1 : Tendsto (fun h => quadratic h (i h) (v h) (ψ A h t) - wave h^2 * m h)
      small (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply tends ha (Eventually.of_forall fun _ => abs_nonneg _) (stretch t * D * circumference)
    filter_upwards [h_pos] with h hh
    have h0 := click_estimate (Local (i h) (smallProbe h (i h) (v h)))
      (fun θ => f h θ / wave h) ((hf h).div_const _) (b:=radius t (i h) (smallProbe h (i h) (v h)))
      (n:=idx h) (r:=extent A h) (t:=t) (fun θ => by
        dsimp only
        rw [←he h hh θ]
        exact orbit_error _ _ _ _ _ _)
    have hs : 0 ≤ stretch t := Real.sqrt_nonneg _
    have hr := R_pos hh
    have he' := (radius_small t hh (i h) (v h) (hi h)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv h) hs) (by positivity))
    have h2 := h0.trans (mul_le_mul_of_nonneg_right he' circumference_pos.le)
    rw [quadratic,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm]
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
    ring
  have h2 : Tendsto (fun h => wave h^2*m h - averageR (fun x => f h x^2/2)) small (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (hb.mono fun h hu => averaged_error (hf h) _ (wave_pos h) C hu)
      (by simpa only [div_pow,one_pow,mul_one_div,zero_pow (by decide : 2 ≠ 0),mul_zero] using
        (inv_wave.pow 2).const_mul (C^4))
  simpa only [sub_add_sub_cancel,zero_add] using h1.add h2

#print axioms averaged_error
#print axioms second_moment

end ADM.Gowdy.Beam
