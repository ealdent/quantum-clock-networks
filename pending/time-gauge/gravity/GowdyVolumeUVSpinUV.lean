import GowdyVolumeUVSmoothBoundBase

/-! # Uniform ultraviolet bound for the transformed vacuum spinor

Rotating the second component after adding a quadratic multiple of the first
cancels the large diagonal frequency. The remaining derivative is quadratic in
the shear rate on any fixed compact time interval.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

private def rotated (w : ℝ) (u v : ℝ → ℂ) (t : ℝ) : ℂ :=
  Weyl.phase (w * Real.exp t) * (v t + (shearRate w t : ℂ)^2 * u t / 4)

private def remainder (w : ℝ) (u v : ℝ → ℂ) (t : ℝ) : ℂ :=
  Weyl.phase (w * Real.exp t) *
    (-Complex.I * (shearRate w t : ℂ) / 2 * v t - (shearRate w t : ℂ)^2 * u t / 2 +
      (shearRate w t : ℂ)^2 * (Complex.I * (shearRate w t : ℂ) / 4 * v t) / 4)

private theorem rotated_deriv {w : ℝ} {u v : ℝ → ℂ}
    (h : SmoothSystem w u v) (hw : w ≠ 0) (t : ℝ) :
    HasDerivAt (rotated w u v) (remainder w u v t) t := by
  have hd := VolumeSubtract.phase_deriv ((Real.hasDerivAt_exp t).const_mul w)
  have hg := (shearRate_deriv w t).ofReal_comp
  refine (hd.fun_mul ((h.dv t).fun_add (((hg.fun_pow 2).fun_mul (h.du t)).div_const 4))).congr_deriv ?_
  simp only [remainder, Complex.ofReal_neg, Complex.ofReal_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linear_combination (Weyl.phase (w * Real.exp t) * Complex.I * (shearRate w t : ℂ) * u t / 4)
    * (shear_mul_c hw t)

private theorem norm_four : ‖(4:ℂ)‖ = 4 := by
  simpa only [Complex.ofReal_ofNat] using Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)

private theorem remainder_bound {w t D T : ℝ} {u v : ℝ → ℂ}
    (hT : 0 ≤ T) (hD : 0 ≤ D) (hd : D ≤ 1) (hs : D*T ≤ 2)
    (hg : |shearRate w t| ≤ D) (hu : ‖u t‖ ≤ 3) (hv : ‖v t‖ ≤ D*T) :
    ‖remainder w u v t‖ ≤ (T + 4) * D^2 := by
  have h2 : ‖(2:ℂ)‖ = 2 := by
    simpa only [Complex.ofReal_ofNat] using Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)
  rw [remainder, norm_mul, Weyl.phase_norm, one_mul]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) (le_refl _)).trans ?_
  simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, h2, norm_four, one_mul]
  calc
    _ ≤ D / 2 * (D*T) + D^2 * 3 / 2 + D^2 * (1 / 4 * 2) / 4 := by
      have hh := hg.trans hd
      have hx := hv.trans hs
      gcongr
    _ ≤ _ := by nlinarith only [sq_nonneg D, mul_nonneg hT (sq_nonneg D)]

/-- If the shear rate is at most `D` on an interval of length at most `T`,
the second component issuing from the vacuum is bounded by a constant times
`D²`. The estimate applies in both time directions. -/
theorem SmoothSystem.uv_bound {w a b D T : ℝ} {u v : ℝ → ℂ}
    (h : SmoothSystem w u v) (hw : w ≠ 0)
    (hdet : ∀ t, ‖u t‖^2 - ‖v t‖^2 = 1) (hi : u a = 1)
    (hD : 0 ≤ D) (hd : D ≤ 1) (ht : |b-a| ≤ T) (hs : D*T ≤ 2)
    (hg : ∀ t ∈ uIcc a b, |shearRate w t| ≤ D) :
    ‖v b‖ ≤ ((T + 4)*T + 1) * D^2 := by
  have hT := (abs_nonneg _).trans ht
  have hdt := mul_le_mul_of_nonneg_left ht hD
  have hv₀ : v a = 0 := by
    have he := hdet a
    rw [hi, norm_one] at he
    exact norm_eq_zero.mp (by nlinarith only [he])
  have hl := (h.short_bound hdet hi (D := D/4) (b := b) (by positivity)
    (by linarith only [hdt,hs]) (fun s hmem => by linarith only [hg s hmem])).1
  have hv (t) (hm : t ∈ uIcc a b) : ‖v t‖ ≤ D*T := by
    linarith only [hl t hm,hdt]
  have hu (t) (hm : t ∈ uIcc a b) : ‖u t‖ ≤ 3 := by
    nlinarith only [hdet t,norm_nonneg (v t),(hv t hm).trans hs]
  have hz := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := rotated w u v) (f' := remainder w u v)
    (fun s _ => (rotated_deriv h hw s).hasDerivWithinAt)
    (fun s hm => remainder_bound hT hD hd hs (hg s hm) (hu s hm) (hv s hm))
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs] at hz
  have ha : ‖rotated w u v a‖ ≤ D^2 / 4 := by
    rw [rotated,hv₀,hi,zero_add,mul_one,norm_mul,Weyl.phase_norm,one_mul,
      norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_four]
    have he := hg a left_mem_uIcc
    gcongr
  have hb : ‖(shearRate w b : ℂ)^2 * u b / 4‖ ≤ D^2 * 3 / 4 := by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_four]
    have he := hg b right_mem_uIcc
    have hf := hu b right_mem_uIcc
    gcongr
  have hh : ‖v b‖ ≤ ‖rotated w u v b‖ + ‖(shearRate w b : ℂ)^2 * u b / 4‖ := by
    rw [rotated,norm_mul,Weyl.phase_norm,one_mul]
    refine le_trans ?_ (norm_sub_le _ _)
    rw [add_sub_cancel_right]
  have he := hz.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  linarith only [hh,hb,ha,he,norm_le_norm_sub_add (rotated w u v b) (rotated w u v a)]

#print axioms SmoothSystem.uv_bound

/-- Uniform second-order suppression in the inverse frequency.
The `|k|²` factor holds up to the puncture at zero scale momentum. -/
theorem spin_uv (a L U K : ℝ) (hl : L ≤ a) (hu : a ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ {k : ℝ}, k ≠ 0 → |k| ≤ K →
      ∀ b ∈ Icc L U, ‖(spin (omega k n) a b vacLabel.val).2‖ ≤ C * |k|^2 / ((n:ℝ)+1)^2 := by
  let T := U-L
  let A := Real.exp (-L) / (8 * Real.pi)
  have hT : 0 ≤ T := sub_nonneg.mpr (hl.trans hu)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨((T+4)*T+1)*A^2, by positivity, ?_⟩
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one : (n:ℝ) ≤ n+1))
      tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => A*K/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hlim' : Tendsto (fun n : ℕ => A*K/((n:ℝ)+1)*T) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul_const T
  filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hlim'.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 2))] with n hn₁ hn₂
  intro k hk hK b hb
  let D := A * |k| / ((n:ℝ)+1)
  have hD : 0 ≤ D := by unfold D; positivity
  have hmax : D ≤ A*K/((n:ℝ)+1) := by unfold D; gcongr
  have ht : |b-a| ≤ T := by
    rw [abs_le]
    unfold T
    constructor <;> linarith only [hb.1,hb.2,hl,hu]
  have hg (t) (hm : t ∈ uIcc a b) : |shearRate (omega k n) t| ≤ D := by
    have hL := (le_min hl hb.1).trans hm.1
    rw [shearRate_omega,abs_mul,abs_of_pos (by positivity :
      0 < Real.exp (-t) / (8 * Real.pi * ((n:ℝ)+1)))]
    calc
      _ ≤ |k| * (Real.exp (-L) / (8 * Real.pi * ((n:ℝ)+1))) := by gcongr
      _ = D := by unfold D A; rw [← div_div]; ring
  have he := (spin_evolves (omega_ne hk n) a vacLabel.val).uv_bound (omega_ne hk n)
    (fun t => spin_det (omega k n) a t vacLabel) (a := a) (by rw [spin_self]; rfl)
    hD (hmax.trans hn₁) ht ((mul_le_mul_of_nonneg_right hmax hT).trans hn₂) hg
  refine he.trans_eq ?_
  unfold D
  rw [div_pow,mul_pow]
  ring

#print axioms spin_uv

end ADM.Gowdy.VolumeUV
