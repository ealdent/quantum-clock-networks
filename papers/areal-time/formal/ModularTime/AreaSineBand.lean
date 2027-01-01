import ModularTime.AreaHistoryPhase

/-! A uniform lower bound for a weighted band of sampled phases.
Pair high j with j-h where hδ lies between 1/8 and 1/4. -/
noncomputable section
namespace ModularTime.Gowdy.History
open Real Finset
set_option maxHeartbeats 950000
variable {δ x y : ℝ} {h j J N : ℕ}

def wave (δ : ℝ) (j : ℕ) := δ^2 + sin (j*δ)^2
def kernel (δ : ℝ) (j : ℕ) := min 1 (((j:ℝ)*δ)^2)

theorem wave_nn (δ : ℝ) (j : ℕ) : 0 ≤ wave δ j := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem small_sin (hx : 0 ≤ x) (hu : x ≤ 1) : x^2 ≤ 4*sin x^2 := by
  have hh := (abs_le.mp (Real.sin_bound (x:=x) (by rwa [abs_of_nonneg hx]))).1
  rw [abs_of_nonneg hx] at hh
  have h3 : x^3 ≤ x := by simpa using (pow_le_pow_of_le_one hx hu (show 1 ≤ 3 by omega))
  have h4 : x^4 ≤ x := by simpa using (pow_le_pow_of_le_one hx hu (show 1 ≤ 4 by omega))
  have hl : x ≤ 2*sin x := by linarith
  simpa only [mul_pow,show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ hx hl 2

theorem separated (x y : ℝ) :
    sin (x-y)^2 ≤ 2*(sin x^2 + sin y^2) := by
  have hs (a b : ℝ) : (sin a * cos b)^2 ≤ sin a ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      linarith only [sin_sq_add_cos_sq b,sq_nonneg (sin b)])
  rw [sin_sub]
  linarith only [hs x y,hs y x,sq_nonneg (sin x*cos y+sin y*cos x)]

theorem offset (hd : 0 < δ) (hu : δ ≤ 1/8) :
    ∃ h : ℕ, 1/8 ≤ h*δ ∧ h*δ ≤ 1/4 := by
  let h := ⌊(1/4)/δ⌋₊
  have h1 : (h:ℝ) ≤ (1/4)/δ := Nat.floor_le (by positivity)
  have h2 : (1/4)/δ < (h:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨h,by linarith only [(div_lt_iff₀ hd).mp h2,hu],(le_div_iff₀ hd).mp h1⟩

theorem step (hd : 0 < δ) (hJ : J*δ ≤ 1/4) (hl : 1/8 ≤ h*δ) (hu : h*δ ≤ 1/4)
    (hj : 1 < j*δ) :
    J ≤ j-h ∧ h ≤ j-h ∧ 1 ≤ 512*(wave δ j + wave δ (j-h)) := by
  have ha : J+h ≤ j := by
    have : (J:ℝ)+h ≤ j := le_of_mul_le_mul_right (by linarith only [hJ,hu,hj]) hd
    exact_mod_cast this
  have hb : h+h ≤ j := by
    have : (h:ℝ)+h ≤ j := le_of_mul_le_mul_right (by linarith only [hu,hj]) hd
    exact_mod_cast this
  have he : (j:ℝ)*δ-((j-h:ℕ):ℝ)*δ = h*δ := by rw [Nat.cast_sub (by omega)];ring
  have hh := separated (j*δ) (((j-h:ℕ):ℝ)*δ)
  rw [he] at hh
  have hh' := small_sin (x:=h*δ) (by positivity) (by linarith)
  unfold wave
  have hs := pow_le_pow_left₀ (by norm_num) hl 2
  exact ⟨by omega,by omega,by linarith only [hh,hh',sq_nonneg δ,hs]⟩

theorem weight_move (hj : 0 < j) (hh : h ≤ j-h) (b : ℝ) :
    (j:ℝ)^b ≤ 2^|b| * ((j-h:ℕ):ℝ)^b := by
  let k := ((j-h:ℕ):ℝ)
  have hk : 0 < k := by unfold k; exact_mod_cast (show 0 < j-h by omega)
  have hl : 1 ≤ (j:ℝ)/k := (one_le_div hk).mpr (by
    unfold k; exact_mod_cast Nat.sub_le j h)
  have hu : (j:ℝ)/k ≤ 2 := (div_le_iff₀ hk).mpr (by
    unfold k; exact_mod_cast (show j ≤ 2*(j-h) by omega))
  have ht := (Real.rpow_le_rpow_of_exponent_le hl (le_abs_self b)).trans
    (Real.rpow_le_rpow (by positivity) hu (abs_nonneg b))
  rw [Real.div_rpow (by positivity) hk.le] at ht
  exact (div_le_iff₀ (by positivity : 0 < k^b)).mp ht

theorem upper_wave (hj : 1 ≤ (j:ℝ)) (h : δ^2 ≤ x) :
    wave δ j ≤ (2+x)*kernel δ j := by
  unfold wave kernel
  rcases le_total 1 (((j:ℝ)*δ)^2) with hl|hl
  · rw [min_eq_left hl,mul_one]
    linarith only [h,Real.sin_sq_add_cos_sq (j*δ),sq_nonneg (cos (j*δ))]
  rw [min_eq_right hl]
  have hx : 0 ≤ x := (sq_nonneg _).trans h
  have hs : δ^2 ≤ ((j:ℝ)*δ)^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hj)
  linarith only [hs,sin_sq_le_sq (x:=j*δ),mul_nonneg hx (sq_nonneg (j*δ))]

end ModularTime.Gowdy.History
