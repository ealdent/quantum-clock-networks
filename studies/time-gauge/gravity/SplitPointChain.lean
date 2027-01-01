import SplitDispWaveOrthogonal
import SplitThreeCurvWave
import SplitNyquistBase

/-! # A positive chain rule defect for the unshifted centered derivative -/
noncomputable section
namespace ADM.Split.PointChain
open SplitLimit TorusSpace SplitADM Repeat Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

def A (n : ℕ) : Cell n → ℝ := sample n (cs 0)

def B (n : ℕ) : Module.End ℝ (Cell n → ℝ) := -gridDiff n 0 r1

def F : R := (2 : ℝ) • (sn 0 * cs 0)

def J (n : ℕ) : ℝ :=
  2 * mean n (sample n F * ((2 : ℝ) • (A n * B n (A n)) - B n (A n * A n)))

theorem eval_F (x : Point) : eval x F = Real.sin (2 * x 0) := by
  rw [F, map_smul, map_mul, smul_eq_mul, sn_eval, cs_eval, Real.sin_two_mul, mul_assoc]

theorem sample_F (n : ℕ) : sample n F = Dispersion.sinMode n 2 0 := by
  funext x
  rw [sample, eval_F, Dispersion.sinMode_apply, Int.cast_ofNat, add_zero]

/-- The entire defect is a single second harmonic, even before averaging. -/
theorem defect (n : ℕ) :
    (2 : ℝ) • (A n * B n (A n)) - B n (A n * A n) =
      (Real.sin (mesh n) * (1 - Real.cos (mesh n)) / mesh n) • sample n F := by
  have hs : A n * A n = sample n (cs 0 * cs 0) := by
    funext x
    simp only [A, sample, Pi.mul_apply, map_mul]
  rw [hs]
  unfold A B
  rw [LinearMap.neg_apply, LinearMap.neg_apply, ← sample_center, ← sample_center,
    Dispersion.r1_h]
  funext x
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.smul_apply, F, sample,
    SplitLimit.center, map_smul, map_sub, map_mul, eval_translate, cs_eval, sn_eval,
    Pi.add_apply, smul_eq_mul, axis, if_true, mul_one, Real.cos_add,
    Real.cos_neg, Real.sin_neg]
  ring

theorem closed (n : ℕ) (hn : 20 ≤ n) :
    J n = Real.sin (mesh n) * (1 - Real.cos (mesh n)) / mesh n := by
  have ha : Dispersion.Nonalias n 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num : (0:ℤ) < 2*2) h
    omega
  rw [J, defect, mul_smul_comm, map_smul, smul_eq_mul, ← sq, sample_F,
    Dispersion.mean_sin_sq ha]
  ring

theorem positive (n : ℕ) (hn : 20 ≤ n) : 0 < J n := by
  have hs := (div_pos_iff_of_pos_right (mesh_pos n)).mp (Three.sin_ratio_pos n hn)
  have hc : 0 < 1 - Real.cos (mesh n) := by
    nlinarith [Real.sin_sq_add_cos_sq (mesh n), sq_pos_of_pos hs]
  rw [closed n hn]
  exact div_pos (mul_pos hs hc) (mesh_pos n)

theorem limit : Tendsto (fun n => J n / mesh n ^ 2) atTop (𝓝 (1/2)) := by
  have h := (((Dispersion.centered_limit 1).mul
    (((Dispersion.centered_limit (1/2)).pow 2).const_mul 2)).comp Dispersion.mesh_punctured)
  norm_num [Function.comp_def] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 20] with n hn
  have hc : 1 - Real.cos (mesh n) = 2 * Real.sin (1/2 * mesh n)^2 := by
    have h₂ := Real.cos_two_mul' (1/2 * mesh n)
    rw [show 2 * (1/2 * mesh n) = mesh n by ring] at h₂
    linarith only [h₂, Real.sin_sq_add_cos_sq (1/2 * mesh n)]
  rw [closed n hn, hc]
  ring

#print axioms A
#print axioms B
#print axioms F
#print axioms J
#print axioms eval_F
#print axioms sample_F
#print axioms defect
#print axioms closed
#print axioms positive
#print axioms limit
end ADM.Split.PointChain
