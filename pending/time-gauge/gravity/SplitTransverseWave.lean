import SplitTransverseWaveAverage

/-! The eight-step secant is a radius-four centered difference at the midpoint. -/
noncomputable section
namespace ADM.Split.TransverseWave
open SplitLimit TorusSpace Finset SplitADM Repeat Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

private def four := Radius.fixed 4 (by decide)

private def secant (n : ℕ) (f : R) : R :=
  translate (four.h n • axis 0) (SplitLimit.center 0 (four.h n) f)

private theorem secant_limit (f : R) : Joint (fun n => secant n f) (chart.d 0 f) := by
  have hv : Tendsto (fun n => four.h n • axis 0) atTop (𝓝 0) := by
    simpa only [zero_smul] using four.small.smul_const (axis 0)
  exact ((Jets.const f).center 0 four).base.translate hv

private theorem secant_value (n : ℕ) (f : R) (x : Cell n) :
    sample n (secant n f) x =
      (8 * mesh n)⁻¹ * (SplitLimit.shift n (eight.steps n) (sample n f) x - sample n f x) := by
  have he : four.h n • axis 0 + four.h n • axis 0 = offset n (eight.steps n) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [axis, four, Radius.h, Radius.fixed, offset, eight, Near.fixed]
      ring
    simp [axis, hi, Ne.symm hi, offset, eight, Near.fixed]
  have hh : 2 * four.h n = 8 * mesh n := by
    simp [four, Radius.h, Radius.fixed]
    ring
  change _ = (8 * mesh n)⁻¹ * (sample n f (x + rot n (eight.steps n)) - sample n f x)
  rw [← sample_translate]
  simp only [sample, secant, eval_translate, SplitLimit.center, map_smul, map_sub, smul_eq_mul,
    neg_smul, add_assoc, he, add_neg_cancel, add_zero, hh]

private theorem normalized_mean (n : ℕ) (f g : R) :
    mean n (fun x => (sample n f x - SplitLimit.shift n (eight.steps n) (sample n f) x)^2 *
      (gridDiff n 1 r1 (sample n g) x)^2) / (mesh n)^2 =
    64 * mean n (sample n ((secant n f * secant n f) *
      (SplitLimit.center 1 (r1.h n) g * SplitLimit.center 1 (r1.h n) g))) := by
  have hpow : (mesh n)^2 ≠ 0 := pow_ne_zero _ (mesh_pos n).ne'
  rw [div_eq_iff hpow, mul_right_comm (64:ℝ), ← smul_eq_mul (64 * (mesh n)^2), ← map_smul]
  apply congrArg (mean n)
  funext x
  have hmul (a b : R) : sample n (a*b) x = sample n a x * sample n b x :=
    map_mul (eval (node n x)) a b
  simp only [Pi.smul_apply, smul_eq_mul, hmul, sample_center, secant_value]
  have hm := (mesh_pos n).ne'
  field_simp
  ring

theorem scaled_limit (f g : R) :
    Tendsto (fun n => mean n (fun x =>
      (sample n f x - SplitLimit.shift n (eight.steps n) (sample n f) x)^2 *
        (gridDiff n 1 r1 (sample n g) x)^2) / (mesh n)^2)
      atTop (𝓝 (64 * avg ((chart.d 0 f)^2 * (chart.d 1 g)^2))) := by
  have h := secant_limit f
  have k := ((Jets.const g).center 1 r1).base
  simp only [normalized_mean]
  simpa only [sq] using (((h.mul h).mul (k.mul k)).mean_limit).const_mul 64

theorem limit :
    Tendsto (fun n => mean n (fun x =>
      (sample n c x - SplitLimit.shift n (eight.steps n) (sample n c) x)^2 *
        (gridDiff n 1 r1 (sample n w) x)^2) / (mesh n)^2)
      atTop (𝓝 80) := by
  have h := scaled_limit c w
  rw [continuum, show (64:ℝ) * (5/4) = 80 by norm_num] at h
  exact h

#print axioms scaled_limit
#print axioms limit
end ADM.Split.TransverseWave
