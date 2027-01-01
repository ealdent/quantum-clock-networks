import GowdyBeamChargeLaw

/-! # Charge concentration at every area, uniformly over choices of observation area -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum
open Defect (J)
variable {B : Prescription} {d h A : ℝ}

def limitConstant (A : ℝ) := 2*‖avgMap‖^2 * gain A^2 / circumference^2

theorem budget_le (hh : 0 < h) (hw : 0 < mass A h) (i : ℕ) (hi : freq i ≤ wave h) :
    budget A h i ≤ limitConstant A * (wave h^2 / (R h * mass A h))^2 := by
  have hr := R_pos hh
  have hc := circumference_pos
  have hk := freq_pos i
  have hg := freq_one i
  have hp := wave_gt h
  have hR : h = 1/(R h)^2 := (eq_div_iff (by positivity)).mpr (scaled_R hh)
  have h1 : 1 + 1/(8*freq i^2) ≤ 2 := by
    have h2 : 1 ≤ 8*freq i^2 := by nlinarith
    linarith [one_div_le_one_div_of_le zero_lt_one h2]
  have h2 : freq i ≤ (wave h^2)^2 :=
    hi.trans (le_trans (by nlinarith : wave h ≤ wave h^2) (by nlinarith [sq_nonneg (wave h^2-1)]))
  calc
    budget A h i = (‖avgMap‖^2 * gain A^2 / circumference^2) *
        ((1 + 1/(8*freq i^2)) * freq i) / (R h * mass A h)^2 := by
      rw [budget,extent,density]
      nth_rw 1 [hR]
      field_simp
    _ ≤ (‖avgMap‖^2 * gain A^2 / circumference^2) *
        (2 * (wave h^2)^2) / (R h * mass A h)^2 := by gcongr
    _ = _ := by rw [limitConstant,div_pow]; ring

theorem charge_risk (H : Strict B) (hA : 0 < A) (hd : d^2 = 1)
    (i : ℝ → ℕ)
    (hi : ∀ h, (data (idx h) (extent A h)).val (i h) = launch (freq (i h)) d (extent A h))
    (hk : ∀ h, freq (i h) ≤ wave h) (t : ℝ → Time) :
    Tendsto (fun h => risk (chargeLaw H (i h) (ψ A h (t h))) h (d*J A)) small (𝓝 0) := by
  have hu := ((precision hA).pow 2).const_mul (limitConstant A)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    integral_nonneg (fun _ => sq_nonneg _)) ?_ hu
  filter_upwards [h_pos,mass_pos hA] with h hh hw
  exact (signed_moment H hh hw hd (hi h) (t h)).2.trans (budget_le hh hw _ (hk h))

theorem low_signed (H : Strict B) (hA : 0 < A) (t : ℝ → Time) :
    Tendsto (fun h => risk (chargeLaw H 0 (ψ A h (t h))) h (J A)) small (𝓝 0) := by
  have hh := charge_risk H hA (by norm_num : (1:ℝ)^2 = 1) (fun _ => 0)
    (fun h => by rw [low_freq,low_data]) (fun h => low_freq.le.trans (wave_gt h).le) t
  simpa only [one_mul] using hh

theorem high_signed (H : Strict B) (hA : 0 < A) (t : ℝ → Time) :
    Tendsto (fun h => risk (chargeLaw H (idx h+1) (ψ A h (t h))) h (-J A)) small (𝓝 0) := by
  have hh := charge_risk H hA (by norm_num : (-1:ℝ)^2 = 1) (fun h => idx h+1)
    (fun h => by rw [high_freq,high_data]) (fun h => (high_freq (idx h)).le) t
  simpa only [neg_one_mul] using hh

#print axioms low_signed
#print axioms high_signed

end ADM.Gowdy.Beam
