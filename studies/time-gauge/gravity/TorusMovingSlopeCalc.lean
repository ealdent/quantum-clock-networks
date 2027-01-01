import TorusMovingSlopeBase

/-! # Sharp optimization at zero energy and conversion to the physical mode basis -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open LatticeCharge (Site idx)
open TorusAtlas (Atlas weaken shearUnit wave)
open TorusAtlas.Clip (Window domain)
open Osgood
open LatticeAtlas (envelope envelope_pos)
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

variable {s c a T ε D B L C t E K : ℝ} {u : Atlas s c}
  {d z v : Input} {γ : ℝ → Input}

/-- Constant from probing with step (a/D) √E for 0 < E ≤ D. -/
def slopeShear (a D K : ℝ) : ℝ := (1 + K * (a/D)^2) / (a/D)

def slopeWave (a K : ℝ) : ℝ := (1 + 9*K*a^2) / a

theorem shear_slope_bound (ha : 0 < a) (hk : 1 ≤ K) (he : 0 ≤ E)
    (hD : 1 ≤ D) (hed : E ≤ D)
    (hx : ∀ r : ℝ, 0 < r → r ≤ a → r * |L| ≤ E + K * (r*1)^2) :
    |L| ≤ slopeShear a D K * sqrt E := by
  have hk₀ : 0 < K := zero_lt_one.trans_le hk
  have hd₀ : 0 < D := zero_lt_one.trans_le hD
  rcases he.eq_or_lt with hh|hh
  · rw [← hh,Real.sqrt_zero,mul_zero]
    by_contra! hl
    let r := min a (|L| / (2*K))
    have hr : 0 < r := lt_min ha (by positivity)
    have hr' : r * (2*K) ≤ |L| :=
      (le_div_iff₀ (by positivity : 0 < 2*K)).mp (min_le_right _ _)
    have hb := hx r hr (min_le_left _ _)
    rw [← hh,zero_add,mul_one,show K * r^2 = r * (K*r) by ring] at hb
    have hu := (mul_le_mul_iff_right₀ hr).mp hb
    linarith only [hl,hr',hu]
  let b := a / D
  have hb : 0 < b := div_pos ha hd₀
  have hs : 0 < sqrt E := Real.sqrt_pos.mpr hh
  have hl : sqrt E ≤ D := by
    apply le_of_sq_le_sq _ hd₀.le
    rw [Real.sq_sqrt he]
    exact hed.trans (by nlinarith)
  have hr : b * sqrt E ≤ a :=
    (mul_le_mul_of_nonneg_left hl hb.le).trans_eq (div_mul_cancel₀ a hd₀.ne')
  apply (mul_le_mul_iff_right₀ (mul_pos hb hs)).mp
  refine (hx _ (mul_pos hb hs) hr).trans_eq ?_
  change _ = b * sqrt E * ((1 + K * b^2)/b * sqrt E)
  calc
    _ = (1 + K * b^2) * sqrt E ^ 2 := by
      rw [mul_one,mul_pow,Real.sq_sqrt he]
      ring
    _ = _ := by field_simp

theorem wave_slope_bound (ha : 0 < a) (hk : 1 ≤ K) (he : 0 ≤ E) (i : Site)
    (hx : ∀ r : ℝ, 0 < r → r ≤ a → r * |L| ≤ E +
      K * (r * (3 * TensorForm.K (idx i 0)^2 * envelope (idx i 0)))^2) :
    |L| ≤ slopeWave a K * (E + TensorForm.K (idx i 0)^4 * envelope (idx i 0)^2) := by
  rw [slopeWave,div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm |L|]
  refine (hx _ ha le_rfl).trans ?_
  have hk₀ := zero_le_one.trans hk
  have h₁ : 0 ≤ 9*K*a^2*E := by positivity
  have h₂ : 0 ≤ TensorForm.K (idx i 0)^4 * envelope (idx i 0)^2 := by positivity
  linarith only [h₁,h₂]

theorem shear_mag (F : Differential) (j : Fin 5) :
    magBand F (.inl j) = |F (shearQ j)| + |F (shearP j)| := by
  simp [magBand,posBand,momBand,basisBand,shearQ,shearP,show ((0,0,0) : Input) = 0 by rfl]

theorem stored_mag (F : Differential) (i : Site) :
    envelope (idx i 0) * magBand F (.inr i) =
      (|F (storedQ i 0)| + |F (storedQ i 1)|) + (|F (storedP i 0)| + |F (storedP i 1)|) := by
  have hq (k : Fin 2) : |F (storedQ i k)| = envelope (idx i 0) * |F (0,wave i k,0)| := by
    have h : storedQ i k = envelope (idx i 0) • ((0,wave i k,0) : Input) := by
      change (0,envelope (idx i 0) • wave i k,0) = _
      simp
    rw [h,map_smul,smul_eq_mul,abs_mul,abs_of_pos (envelope_pos _)]
  have hp (k : Fin 2) : |F (storedP i k)| = envelope (idx i 0) * |F (0,0,wave i k)| := by
    have h : storedP i k = envelope (idx i 0) • ((0,0,wave i k) : Input) := by
      change (0,0,envelope (idx i 0) • wave i k) = _
      simp
    rw [h,map_smul,smul_eq_mul,abs_mul,abs_of_pos (envelope_pos _)]
  simp only [magBand,posBand,momBand,basisBand,hq,hp,mul_add]

#print axioms shear_slope_bound
#print axioms wave_slope_bound
#print axioms shear_mag
#print axioms stored_mag

end ADM.Quantum.Motion.Moving
