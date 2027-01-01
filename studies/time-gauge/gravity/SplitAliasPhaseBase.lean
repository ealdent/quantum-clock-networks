import SplitAliasCost

/-! # Exact Fourier phases of the mixed defect and its lapse pairing -/
noncomputable section
namespace ADM.Split.AliasPhase
open SplitLimit TorusSpace SplitADM Repeat Real
open KernelMove (D0)
open MixTest (cost defect)
open Dispersion (cosMode sinMode cosMode_apply sinMode_apply)
open AliasCost (k profile f)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

theorem shifted_profile (n j : ℕ) (A : ℝ) (q : Point) :
    sample n (translate q (profile j A)) = A • cosMode n (k j) ((k j:ℝ) * q 0) := by
  funext x
  rw [sample, eval_translate, AliasCost.profile, map_smul, Pi.smul_apply, cosMode_apply]
  change A • cos ((k j:ℝ) * (node n x + q) 0 + 0) = _
  rw [Pi.add_apply, mul_add, add_zero]

theorem shifted_lapse (n : ℕ) (q : Point) :
    sample n (translate q f) = (2:ℝ) • (1 : Cell n → ℝ) - sinMode n 1 (q 0) := by
  funext x
  simp only [sample, eval_translate, AliasCost.f, map_sub, map_ofNat, sn_eval, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, sinMode_apply,
    Int.cast_one, one_mul]

private theorem d_cos (n : ℕ) (m : ℤ) (θ : ℝ) :
    (-D0 n) (cosMode n m θ) = (sin (m * mesh n) / mesh n) • sinMode n m θ := by
  have h := Dispersion.diff_cos n m θ r1
  rw [Dispersion.r1_h] at h
  rw [LinearMap.neg_apply]
  change -FlatPair.difference r1 0 (cosMode n m θ) = _
  rw [h, neg_smul, neg_neg]

private theorem angle (n : ℕ) (m : ℤ) (θ : ℝ) (x : Cell n) :
    ((2*m:ℤ):ℝ) * node n x 0 + 2*θ = 2 * ((m:ℝ) * node n x 0 + θ) := by
  push_cast
  ring

/-- The phase doubles along with the frequency in the quadratic defect. -/
theorem mode_defect (n : ℕ) (m : ℤ) (A θ : ℝ) :
    defect (-D0 n) (A • cosMode n m θ) =
      (A^2 * sin (m * mesh n) * (1 - cos (m * mesh n)) / mesh n) •
        sinMode n (2*m) (2*θ) := by
  have h : (-D0 n) 1 = 0 := by rw [LinearMap.neg_apply, KernelMove.D0_one, neg_zero]
  have hh : cosMode n m θ * cosMode n m θ =
      (1/2 : ℝ) • (1 + cosMode n (2*m) (2*θ)) := by
    funext x
    rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.one_apply,
      cosMode_apply, cosMode_apply, angle, cos_two_mul]
    ring
  have hs : cosMode n m θ * sinMode n m θ = (1/2:ℝ) • sinMode n (2*m) (2*θ) := by
    funext x
    rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, cosMode_apply, sinMode_apply,
      sinMode_apply, angle, sin_two_mul]
    ring
  rw [MixTest.defect, map_smul, d_cos, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, hs, smul_mul_assoc, mul_smul_comm, hh,
    map_smul, map_smul, map_smul, map_add, h, zero_add, d_cos]
  simp only [smul_smul, ← sub_smul, Int.cast_mul, Int.cast_ofNat, mul_assoc, sin_two_mul]
  congr 1
  ring

private theorem sideband {n j : ℕ} (hn : W.index j ≤ n) :
    ¬ ((n+1:ℕ):ℤ) ∣ 2*k j-1 := by
  intro hd
  have := Int.le_of_dvd (by unfold AliasCost.k; omega : 0 < 2*k j-1) hd
  unfold AliasCost.k W.index at *
  omega

/-- On the chosen grid and any refinement, only the sum frequency can contribute. -/
theorem read_sine {n j : ℕ} (hn : W.index j ≤ n) (θ : ℝ) (q : Point) :
    2 * mean n (sample n (translate q f) * sinMode n (2*k j) θ) =
      (if ((n+1:ℕ):ℤ) ∣ 2*k j+1 then (1:ℝ) else 0) * cos (θ + q 0) := by
  have h : ¬ ((n+1:ℕ):ℤ) ∣ 2*k j := by
    intro hd
    have := Int.le_of_dvd (by unfold AliasCost.k; omega : 0 < 2*k j) hd
    unfold AliasCost.k W.index at *
    omega
  have hm := sideband hn
  have hs : mean n (sinMode n (2*k j) θ) = 0 :=
    Dispersion.mean_cosMode_zero h _
  rw [shifted_lapse, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, hs, smul_zero,
    mul_comm (sinMode n 1 (q 0)), Dispersion.sinMode, Dispersion.sinMode, Dispersion.mean_pair,
    if_neg hm, show θ - π/2 + (q 0 - π/2) = θ + q 0 - π by ring, cos_sub_pi]
  split_ifs <;> ring

/-- The phases of the wave and the lapse may be prescribed independently. -/
theorem response {n j : ℕ} (hn : W.index j ≤ n) (A θ : ℝ) (q : Point) :
    cost (-D0 n) (A • cosMode n (k j) θ) (translate q f) =
      cost (-D0 n) (sample n (profile j A)) f * cos (2*θ + q 0) := by
  have hm := sideband hn
  rw [AliasCost.sample_profile, AliasCost.mode_cost, if_neg hm, sub_zero, MixTest.cost,
    mode_defect, mul_smul_comm, map_smul, smul_eq_mul, mul_left_comm, read_sine hn]
  ring

#print axioms shifted_profile
#print axioms shifted_lapse
#print axioms mode_defect
#print axioms read_sine
#print axioms response
end ADM.Split.AliasPhase
