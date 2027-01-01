import YamabeShear

/-! Total volume supplies an intrinsic scalar reading, including at metrics
where the local shape density vanishes. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (run sigma sigma_pos sigma_square sigma_fourth exp_eval)
open Shear (pull pull_zero)

def volume (z : Q) : ℝ := avg (g z).v
def volumeTime (r : ℝ) (z : Q) : ℝ := Real.log (volume z) / (2*r)

theorem volume_pos (z : Q) : 0 < volume z := avg_pos _ (g_positive z)

theorem Moves.volumeTime_fixed {X : ℝ → Vec R} {Z : ℝ → Q} (h : Moves X Z) (r t : ℝ) :
    volumeTime r (Z t) = volumeTime r (Z 0) := by
  unfold volumeTime Yamabe.volume
  rw [density_mean (F:=fun s => (g (Z s)).v) h.volume t]

theorem shear_volumeTime (p : Shear.Profile) (z : Q) (t r : ℝ) :
    volumeTime r (pull p t z) = volumeTime r z := by
  simpa only [pull_zero] using (shear_moves p z).volumeTime_fixed r t

theorem run_sigma (r : ℝ) (z : Q) (T : R) (x : Point) :
    eval x (sigma (run r z T)) = Real.exp (r * eval x T) * eval x (sigma z) := by
  apply (pow_left_inj₀ (sigma_pos _ x).le
    (mul_pos (Real.exp_pos _) (sigma_pos _ x)).le (by decide : (4:ℕ) ≠ 0)).mp
  rw [mul_pow,← map_pow,← map_pow,sigma_fourth,sigma_fourth,run,
    ShapeTime.conformal_q,ShapeTime.det_mul,map_mul,map_pow,exp_eval,map_smul,smul_eq_mul,
    ← Real.exp_nat_mul,← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem uniform_sigma (r : ℝ) (z : Q) (s : ℝ) :
    sigma (run r z (s • (1:R))) = Real.exp (r*s) • sigma z := by
  apply eval_ext
  intro x
  rw [run_sigma,map_smul,map_one,smul_eq_mul,mul_one,map_smul,smul_eq_mul]

variable {y z : Q} {r s : ℝ}

theorem volume_scale (h : sigma y = s • sigma z) : volume y = s^2 * volume z := by
  have e : (g y).v = s^2 • (g z).v := by
    rw [← sigma_square,← sigma_square,h]
    apply eval_ext
    intro x
    rw [map_pow,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_pow,map_pow]
  rw [volume,volume,e,map_smul,smul_eq_mul]

theorem volumeTime_scale (hr : r ≠ 0) (h : sigma y = Real.exp s • sigma z) :
    volumeTime r y = volumeTime r z + s / r := by
  rw [volumeTime,volumeTime,volume_scale h,Real.log_mul (pow_ne_zero 2 (Real.exp_pos _).ne')
    (volume_pos z).ne',Real.log_pow,Real.log_exp]
  push_cast
  field_simp
  ring

theorem uniform_time (hr : r ≠ 0) (z : Q) (s : ℝ) :
    volumeTime r (run r z (s • (1:R))) = volumeTime r z + s := by
  rw [volumeTime_scale hr (uniform_sigma r z s),mul_div_cancel_left₀ _ hr]

#print axioms shear_volumeTime
#print axioms run_sigma
#print axioms volumeTime_scale
#print axioms uniform_time
end ADM.Quantum.Yamabe
