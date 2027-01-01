import TensorTail
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Calibration in log volume
The inverse of the half-line probability is Lipschitz on compact
intervals. Its condition number is governed by the worst local slope. -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open Quantum.HJ Quantum.HJ.Flow Set
open scoped Real Topology
set_option maxHeartbeats 1000000

def red (k s : ℝ) := k^2 * Real.exp (-2 * s / 3)
def power (c k s : ℝ) := (hubble c)^2 + red k s
def widthSq (c k s : ℝ) := k^3 / (2 * power c k s)
def signal (c k s : ℝ) := survival (√(widthSq c k s))
def sensitivity (c k s : ℝ) :=
  baseDensity (√(widthSq c k s)) *
    (√(widthSq c k s) * red k s / (3 * power c k s))

variable {c k V T : ℝ}

theorem red_pos (hk : 0 < k) (s : ℝ) : 0 < red k s := by
  unfold red; positivity

theorem power_pos (hk : 0 < k) (c s : ℝ) : 0 < power c k s :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (red_pos hk s)

theorem ws_pos (hk : 0 < k) (c s : ℝ) : 0 < widthSq c k s := by
  have := power_pos hk c s
  unfold widthSq; positivity

theorem signal_eq (hc : c ≠ 0) (hk : 0 < k) (hV : 0 < V) :
    signal c k (Real.log V) = tail (slice (tensor c k (datum c)) V) 1 := by
  have h := spectral_value c (time c V) k hc hk
  rw [Flow.spectrum,(born c k _ hc hk (damped hc) _).2.2.2,div_eq_mul_inv (k^2),
    ← time_area hc hV] at h
  change k^3 * (1/(2*(curvature c k (datum c) V).im)) = power c k (Real.log V) at h
  have h1 : 0 < (curvature c k (datum c) V).im := width_pos c k _ hc hk (damped hc) _
  rw [tensor_tail hc hk,signal,widthSq,← h]
  congr 2
  field_simp

theorem power_deriv (c k s : ℝ) : HasDerivAt (power c k) (-2 * red k s / 3) s := by
  have h := ((((hasDerivAt_id' s).const_mul (-2:ℝ)).div_const 3).exp.const_mul
    (k^2)).const_add ((hubble c)^2)
  convert h using 1
  unfold red; ring

theorem ws_deriv (hk : 0 < k) (c s : ℝ) :
    HasDerivAt (widthSq c k) (2 * widthSq c k s * red k s / (3 * power c k s)) s := by
  have hp := power_pos hk c s
  have h := (hasDerivAt_const s (k^3)).div ((power_deriv c k s).const_mul 2)
    (by simpa only [Pi.mul_apply] using (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hp.ne'))
  convert h using 1
  dsimp [widthSq]; field_simp; ring

theorem signal_deriv (hk : 0 < k) (c s : ℝ) :
    HasDerivAt (signal c k) (-sensitivity c k s) s := by
  have hw := ws_pos hk c s
  have hp := power_pos hk c s
  have h := (survival_deriv _).comp s ((ws_deriv hk c s).sqrt hw.ne')
  convert h using 1
  dsimp [sensitivity]
  have hs := Real.sqrt_pos.mpr hw
  field_simp
  rw [Real.sq_sqrt hw.le]
  ring

theorem sensitivity_pos (hk : 0 < k) (c s : ℝ) : 0 < sensitivity c k s := by
  have := ws_pos hk c s
  have := power_pos hk c s
  have := red_pos hk s
  unfold sensitivity baseDensity
  positivity

theorem sensitivity_continuous (hk : 0 < k) (c : ℝ) : Continuous (sensitivity c k) := by
  have hr : Continuous (red k) := by unfold red; fun_prop
  have hp : Continuous (power c k) := continuous_const.add hr
  have hw : Continuous (widthSq c k) :=
    continuous_const.div (continuous_const.mul hp) (fun s => mul_ne_zero (by norm_num)
      (power_pos hk c s).ne')
  have hd : Continuous baseDensity := by unfold baseDensity; fun_prop
  exact (hd.comp hw.sqrt).mul ((hw.sqrt.mul hr).div (continuous_const.mul hp)
    (fun s => mul_ne_zero (by norm_num) (power_pos hk c s).ne'))

#print axioms signal_eq
#print axioms signal_deriv
#print axioms sensitivity_pos
#print axioms sensitivity_continuous
end ADM.Cone.Volume.WKB
