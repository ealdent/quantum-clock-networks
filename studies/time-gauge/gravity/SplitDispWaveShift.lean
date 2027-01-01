import SplitDispWaveBase

/-! # Exact derivative multipliers for sampled integer modes -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit TorusSpace Finset SplitADM Repeat Real
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {n : ℕ} {k : ℤ}

theorem r1_h (n : ℕ) : r1.h n = mesh n := by simp [r1,Radius.fixed,Radius.h]

theorem r2_h (n : ℕ) : r2.h n = 2 * mesh n := by
  simp [r2,Radius.fixed,Radius.h,mul_comm]

private theorem offset_right (n : ℕ) (r : Radius) : offset n (arm 0 r n) 0 = r.h n := by
  simp [offset_arm,axis]

private theorem offset_left (n : ℕ) (r : Radius) : offset n (-arm 0 r n) 0 = -r.h n := by
  rw [←offset_right]
  simp [offset]

theorem diff_cos (n : ℕ) (k : ℤ) (δ : ℝ) (r : Radius) :
    FlatPair.difference r 0 (cosMode n k δ) =
      (-(sin (k * r.h n) / r.h n)) • sinMode n k δ := by
  funext x
  rw [FlatPair.difference,cosMode_shift,cosMode_shift,offset_right,offset_left,mul_neg,
    cos_neg,sin_neg,Pi.smul_apply,smul_eq_mul]
  ring

theorem diff_sin (n : ℕ) (k : ℤ) (δ : ℝ) (r : Radius) :
    FlatPair.difference r 0 (sinMode n k δ) =
      (sin (k * r.h n) / r.h n) • cosMode n k δ := by
  funext x
  rw [FlatPair.difference,sinMode_shift,sinMode_shift,offset_right,offset_left,mul_neg,
    cos_neg,sin_neg,Pi.smul_apply,smul_eq_mul]
  ring

theorem diff_smul (r : Radius) (a : ℝ) (u : Cell n → ℝ) :
    FlatPair.difference r 0 (a • u) = a • FlatPair.difference r 0 u :=
  map_smul (gridDiff n 0 r) a u

theorem dd_cos (n : ℕ) (k : ℤ) (δ : ℝ) :
    FlatPair.difference r1 0 (FlatPair.difference r1 0 (cosMode n k δ)) =
      (-(sin (k * mesh n) / mesh n)^2) • cosMode n k δ := by
  rw [diff_cos,diff_smul,diff_sin,r1_h,smul_smul,neg_mul,sq]

theorem lap_smul (a : ℝ) (u : Cell n → ℝ) : lap (a • u) = a • lap u := by
  funext x
  simp only [lap,Pi.smul_apply,smul_eq_mul]
  ring

theorem lap_cos (n : ℕ) (k : ℤ) (δ : ℝ) :
    lap (cosMode n k δ) =
      (-(2 * sin (k * mesh n / 2) / mesh n)^2) • cosMode n k δ := by
  have he : cos (k * mesh n) = 1 - 2 * sin (k * mesh n / 2)^2 := by
    have h := cos_two_mul' (k * mesh n / 2)
    rw [show 2 * (k * mesh n / 2) = k * mesh n by ring] at h
    linarith only [h,sin_sq_add_cos_sq (k * mesh n / 2)]
  funext x
  rw [lap,cosMode_shift,cosMode_shift,offset_right,offset_left,r1_h,mul_neg,
    cos_neg,sin_neg,Pi.smul_apply,smul_eq_mul,he]
  ring

#print axioms r1_h
#print axioms r2_h
#print axioms diff_cos
#print axioms diff_sin
#print axioms diff_smul
#print axioms dd_cos
#print axioms lap_smul
#print axioms lap_cos
end ADM.Split.Dispersion
