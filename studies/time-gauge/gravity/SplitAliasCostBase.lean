import SplitMixedGap
import SplitDispWaveOrthogonal

/-! # Exact response of a single smooth harmonic to one fixed positive lapse -/
noncomputable section
namespace ADM.Split.AliasCost
open SplitLimit TorusSpace Filter SplitADM Repeat Real
open KernelMove (D0)
open MixTest (cost defect)
open Dispersion (cosMode sinMode cosMode_apply sinMode_apply)
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

def f : R := 2 - sn 0

theorem f_bounds (x : Point) : 1 ≤ eval x f ∧ eval x f ≤ 3 := by
  rw [f, map_sub, map_ofNat, sn_eval]
  obtain ⟨hl,hu⟩ := abs_le.mp (abs_sin_le_one (x 0))
  constructor <;> linarith

theorem f_pos (x : Point) : 0 < eval x f := lt_of_lt_of_le zero_lt_one (f_bounds x).1

theorem d_cos (n : ℕ) (k : ℤ) :
    (-D0 n) (cosMode n k 0) = (sin (k * mesh n) / mesh n) • sinMode n k 0 := by
  have h := Dispersion.diff_cos n k 0 r1
  rw [Dispersion.r1_h] at h
  rw [LinearMap.neg_apply]
  change -FlatPair.difference r1 0 (cosMode n k 0) = _
  rw [h, neg_smul, neg_neg]

theorem cos_sq (n : ℕ) (k : ℤ) :
    cosMode n k 0 * cosMode n k 0 =
      (1/2 : ℝ) • (1 + cosMode n (2*k) 0) := by
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.one_apply,
    cosMode_apply, Int.cast_mul, Int.cast_ofNat, add_zero, mul_assoc, cos_two_mul]
  ring

theorem cos_sin (n : ℕ) (k : ℤ) :
    cosMode n k 0 * sinMode n k 0 = (1/2 : ℝ) • sinMode n (2*k) 0 := by
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, cosMode_apply, sinMode_apply,
    Int.cast_mul, Int.cast_ofNat, add_zero, mul_assoc, sin_two_mul]
  ring

/-- At every frequency the defect is exactly a second harmonic. -/
theorem mode_defect (n : ℕ) (k : ℤ) (A : ℝ) :
    defect (-D0 n) (A • cosMode n k 0) =
      (A^2 * sin (k * mesh n) * (1 - cos (k * mesh n)) / mesh n) •
        sinMode n (2*k) 0 := by
  have h : (-D0 n) 1 = 0 := by rw [LinearMap.neg_apply, KernelMove.D0_one, neg_zero]
  rw [MixTest.defect, map_smul, d_cos, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, cos_sin, smul_mul_assoc, mul_smul_comm, cos_sq,
    map_smul, map_smul, map_smul, map_add, h, zero_add, d_cos]
  simp only [smul_smul, ← sub_smul, Int.cast_mul, Int.cast_ofNat, mul_assoc, sin_two_mul]
  congr 1
  ring

private theorem mean_sine (n : ℕ) (k : ℤ) : mean n (sinMode n k 0) = 0 := by
  simp [Dispersion.sinMode, Dispersion.mean_cosMode, cos_pi_div_two]

theorem read_sine (n : ℕ) (k : ℤ) :
    2 * mean n (sample n f * sinMode n k 0) =
      (if ((n+1:ℕ):ℤ) ∣ k+1 then (1:ℝ) else 0) -
      (if ((n+1:ℕ):ℤ) ∣ k-1 then (1:ℝ) else 0) := by
  have h : sample n f = (2:ℝ) • (1 : Cell n → ℝ) - sinMode n 1 0 := by
    funext x
    simp only [sample, f, map_sub, map_ofNat, sn_eval, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.one_apply, mul_one, sinMode_apply, Int.cast_one, one_mul, add_zero]
  rw [h, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, mean_sine, smul_zero,
    mul_comm (sinMode n 1 0), Dispersion.sinMode, Dispersion.sinMode, Dispersion.mean_pair,
    sub_self, cos_zero, show (0:ℝ) - π/2 + (0 - π/2) = -π by ring, cos_neg, cos_pi]
  split_ifs <;> norm_num

/-- The two congruence tests distinguish a genuine mode from its reflection. -/
theorem mode_cost (n : ℕ) (k : ℤ) (A : ℝ) :
    cost (-D0 n) (A • cosMode n k 0) f =
      A^2 * sin (k * mesh n) * (1 - cos (k * mesh n)) / mesh n *
      ((if ((n+1:ℕ):ℤ) ∣ 2*k+1 then (1:ℝ) else 0) -
       (if ((n+1:ℕ):ℤ) ∣ 2*k-1 then (1:ℝ) else 0)) := by
  rw [MixTest.cost, mode_defect, mul_smul_comm, map_smul, smul_eq_mul, ← read_sine]
  ring

#print axioms f
#print axioms f_bounds
#print axioms f_pos
#print axioms d_cos
#print axioms cos_sq
#print axioms cos_sin
#print axioms mode_defect
#print axioms read_sine
#print axioms mode_cost
end ADM.Split.AliasCost
