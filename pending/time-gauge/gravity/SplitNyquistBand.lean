import SplitNyquistBase

/-! # Uniform bounds in the principal axial band -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit Filter Real
open scoped Topology
set_option maxHeartbeats 680000
set_option maxRecDepth 2400

/-- Distance in frequency units to the nearer of the origin and a band edge. -/
def folded (h k : ℝ) : ℝ := min |k| (π / h - |k|)

private theorem sine_bounds {h k : ℝ} (hh : 0 < h) (hk : |k*h| ≤ π/2) :
    4/π^2 * k^2 ≤ (sin (k*h) / h)^2 ∧ (sin (k*h) / h)^2 ≤ k^2 := by
  have hsq := pow_le_pow_left₀ (by positivity) (mul_abs_le_abs_sin hk) 2
  rw [mul_pow, div_pow, sq_abs, sq_abs, mul_pow, show (2 : ℝ)^2 = 4 by norm_num] at hsq
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hh), div_le_iff₀ (sq_pos_of_pos hh), mul_assoc]
  exact ⟨hsq, by rw [← mul_pow]; exact sin_sq_le_sq⟩

private theorem folded_mul {h : ℝ} (hh : 0 < h) (k : ℝ) :
    folded h k * h = min |k*h| (π - |k*h|) := by
  rw [folded, min_mul_of_nonneg _ _ hh.le, sub_mul, div_mul_cancel₀ _ hh.ne',
    abs_mul, abs_of_pos hh]

theorem folded_nonneg {h k : ℝ} (hh : 0 < h) (hk : |k*h| ≤ π) : 0 ≤ folded h k := by
  rw [← mul_nonneg_iff_of_pos_right hh, folded_mul hh]
  exact le_min (abs_nonneg _) (sub_nonneg.mpr hk)

private theorem sine_folded {h k : ℝ} (hh : 0 < h) (hk : |k*h| ≤ π) :
    |folded h k * h| ≤ π/2 ∧ (sin (k*h) / h)^2 = (sin (folded h k * h) / h)^2 := by
  rw [abs_of_nonneg (mul_nonneg (folded_nonneg hh hk) hh.le), folded_mul hh]
  have hs : (sin (k*h) / h)^2 = (sin |k*h| / h)^2 := by
    rcases le_total 0 (k*h) with he | he
    · rw [abs_of_nonneg he]
    rw [abs_of_nonpos he, sin_neg, neg_div, neg_sq]
  rcases le_total |k*h| (π - |k*h|) with he | he
  · rw [min_eq_left he]
    exact ⟨by linarith, hs⟩
  rw [min_eq_right he, sin_pi_sub]
  exact ⟨by linarith, hs⟩

/-- Both branches of the original symbol are controlled uniformly. -/
theorem oldSq_bounds {h k : ℝ} (hh : 0 < h) (hk : |k*h| ≤ π) :
    4/π^2 * folded h k ^ 2 ≤ oldSq h k ∧ oldSq h k ≤ 7 * folded h k ^ 2 := by
  obtain ⟨hf, he⟩ := sine_folded hh hk
  obtain ⟨hl, hu⟩ := sine_bounds hh hf
  rw [oldSq, he]
  have h₁ : 1 ≤ 4 - 3 * cos (k*h) := by linarith [cos_le_one (k*h)]
  have h₂ : 4 - 3 * cos (k*h) ≤ 7 := by linarith [neg_one_le_cos (k*h)]
  exact ⟨hl.trans (le_mul_of_one_le_left (sq_nonneg _) h₁),
    mul_le_mul h₂ hu (sq_nonneg _) (by norm_num)⟩

private theorem new_factor (x : ℝ) :
    1 ≤ 4 - 3 * cos x * cos (x/2)^2 ∧ 4 - 3 * cos x * cos (x/2)^2 ≤ 35/8 := by
  have hd : cos x = 2 * cos (x/2)^2 - 1 := by
    simpa only [show 2 * (x/2) = x by ring] using cos_two_mul (x/2)
  have he : cos (x/2)^2 = (cos x + 1)/2 := by linarith
  rw [he]
  constructor
  · nlinarith [cos_sq_le_one x, cos_le_one x]
  nlinarith [sq_nonneg (cos x + 1/2)]

/-- No low-frequency branch at the band edge for the changed symbol. -/
theorem newSq_bounds {h k : ℝ} (hh : 0 < h) (hk : |k*h| ≤ π) :
    4/π^2 * k^2 ≤ newSq h k ∧ newSq h k ≤ 35/8 * k^2 := by
  have hk' : |k/2*h| ≤ π/2 := by
    rw [div_mul_eq_mul_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hk (by norm_num)
  obtain ⟨hl, hu⟩ := sine_bounds hh hk'
  rw [show k/2*h = k*h/2 by ring] at hl hu
  have he : (2 * sin (k*h/2) / h)^2 = 4 * (sin (k*h/2) / h)^2 := by ring
  have h₁ : 4/π^2 * k^2 ≤ (2 * sin (k*h/2) / h)^2 := by
    rw [he]
    linarith only [hl]
  have h₂ : (2 * sin (k*h/2) / h)^2 ≤ k^2 := by rw [he]; linarith only [hu]
  obtain ⟨ha, hb⟩ := new_factor (k*h)
  rw [newSq]
  exact ⟨h₁.trans (le_mul_of_one_le_left (sq_nonneg _) ha),
    mul_le_mul hb h₂ (sq_nonneg _) (by norm_num)⟩

theorem newSq_lower {h k : ℝ} (hh : 0 < h) (hk : |k*h| ≤ π) :
    4/π^2 * k^2 ≤ newSq h k := (newSq_bounds hh hk).1

theorem oldSq_lower {h k : ℝ} (hh : 0 < h) (hk : |k*h| ≤ π) :
    4/π^2 * folded h k ^ 2 ≤ oldSq h k := (oldSq_bounds hh hk).1

/-- When both the axial frequency and its distance from the edge escape,
the original frequency square must diverge. -/
theorem oldSq_escape {ι : Type*} {l : Filter ι} {h k : ι → ℝ}
    (hband : ∀ᶠ j in l, 0 < h j ∧ |k j * h j| ≤ π)
    (hesc : Tendsto (fun j => folded (h j) (k j)) l atTop) :
    Tendsto (fun j => oldSq (h j) (k j)) l atTop :=
  tendsto_atTop_mono' l (hband.mono fun _ h₀ => oldSq_lower h₀.1 h₀.2)
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hesc).const_mul_atTop (by positivity))

theorem newSq_escape {ι : Type*} {l : Filter ι} {h k : ι → ℝ}
    (hband : ∀ᶠ j in l, 0 < h j ∧ |k j * h j| ≤ π)
    (hesc : Tendsto (fun j => |k j|) l atTop) :
    Tendsto (fun j => newSq (h j) (k j)) l atTop := by
  have hs : Tendsto (fun j => k j ^ 2) l atTop := by
    simpa only [Function.comp_def, sq_abs] using
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hesc
  exact tendsto_atTop_mono' l (hband.mono fun _ h₀ => newSq_lower h₀.1 h₀.2)
    (hs.const_mul_atTop (by positivity))

#print axioms folded
#print axioms folded_nonneg
#print axioms oldSq_bounds
#print axioms newSq_bounds
#print axioms newSq_lower
#print axioms oldSq_lower
#print axioms oldSq_escape
#print axioms newSq_escape

end ADM.Split.Dispersion
