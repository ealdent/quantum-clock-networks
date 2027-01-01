import ModularTime.AreaAllocBend
import ModularTime.AreaNoiseLaw

/-! Small changes in the conditional state. The cubic comparison uses explicit
remainders and locates the short branch before applying the Taylor estimates. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.PhaseNoise
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {b B z : ℝ}

theorem balance (h : response b = cos B) :
    (π-b)-sin (π-b) = π*(1-cos B) := by
  rw [sin_pi_sub]
  rw [response,div_eq_iff pi_ne_zero] at h
  linarith only [h]

theorem defect_small (h : B ∈ Icc (0:ℝ) (1/8)) :
    1-cos B ≤ B^2/2 ∧ π*(1-cos B) ≤ 1/32 := by
  have hc : 1-cos B ≤ B^2/2 := by
    have ht := Allocation.lower_cos 0 B
    rw [cos_zero,sin_zero,zero_add] at ht
    linarith
  refine ⟨hc,?_⟩
  have h₁ := pow_le_pow_left₀ h.1 h.2 2
  calc
    π*(1-cos B) ≤ 4*(B^2/2) :=
      mul_le_mul pi_lt_four.le hc (sub_nonneg.mpr (cos_le_one _)) (by norm_num)
    _ ≤ 1/32 := by linarith only [h₁]

theorem short_scale (hb : b ∈ Icc (0:ℝ) π) (hB : B ∈ Icc (0:ℝ) (1/8))
    (h : response b = cos B) : π-b ∈ Icc (0:ℝ) 1 := by
  refine ⟨sub_nonneg.mpr hb.2,?_⟩
  by_contra! ht
  have hl := Allocation.defect_mono ht.le
  dsimp only at hl
  rw [balance h] at hl
  have hu := le_of_abs_le (sin_bound (x := 1) (by norm_num))
  rw [abs_one] at hu
  linarith only [hu,hl,(defect_small hB).2]

theorem short_cubic (hz : z ∈ Icc (0:ℝ) 1) (hB : B ∈ Icc (0:ℝ) (1/8))
    (h : z-sin z=π*(1-cos B)) :
    11*z^3 ≤ 16*(3*π*B^2) ∧
    |z^3-3*π*B^2| ≤ 5/16*(z^4+π*B^4) := by
  have hs := sin_bound (show |z| ≤ 1 by rw [abs_of_nonneg hz.1]; exact hz.2)
  have hc := cos_bound (show |B| ≤ 1 by rw [abs_of_nonneg hB.1]; linarith only [hB.2])
  rw [abs_of_nonneg hz.1] at hs
  rw [abs_of_nonneg hB.1] at hc
  have h₁ := mul_le_mul_of_nonneg_left (defect_small hB).1 pi_pos.le
  have h₂ := pow_le_pow_of_le_one hz.1 hz.2 (show 3 ≤ 4 by decide)
  have ht := mul_le_mul_of_nonneg_left (le_of_abs_le hc) pi_pos.le
  have hl := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hc) pi_pos.le
  refine ⟨by linarith only [le_of_abs_le hs,h,h₁,h₂],abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [h,hl,ht,le_of_abs_le hs,neg_le_of_abs_le hs]

end ModularTime.Gowdy.HistoryReader.PhaseNoise
