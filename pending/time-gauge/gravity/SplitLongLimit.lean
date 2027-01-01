import SplitLongQuantum
import SplitNyquistBase

/-! # A fixed test has a linear defect while a moving test grows quadratically -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Axial Nonalias cosMode sinMode cosProfile)
open NodeShift (spatial DS)
open Three.BetaTest (movedSite)
variable {n : ℕ} {z : Raw n} {u v : R}

open AxialData
variable {k : ℤ} {a b : Cell n → ℝ} {p t : ℝ}

open Real

theorem fixed_rate (k : ℤ) :
    Tendsto (fun n => factor n k / mesh n) atTop (𝓝 (16 * (k : ℝ)^3)) := by
  have h := (Dispersion.centered_limit k).comp Dispersion.mesh_punctured
  have g := (Dispersion.centered_limit (8 * k)).comp Dispersion.mesh_punctured
  convert ((tendsto_const_nhds (x:=(2:ℝ))).mul (h.pow 2)).mul g using 1
  · funext n
    simp only [Function.comp_apply,factor,symbol]
    ring
  · ring

theorem fixed_limit (k : ℤ) : Tendsto (fun n => factor n k) atTop (𝓝 0) := by
  simpa only [div_mul_cancel₀ _ (mesh_pos _).ne',mul_zero] using (fixed_rate k).mul mesh_zero

/-- The mode is below the edge of the principal band by a fixed fraction. -/
def cut (j : ℕ) := W.index (16*j+6)
def fast (j : ℕ) : ℤ := (j : ℤ) + 1

theorem cut_eq (j : ℕ) : cut j = 32 * (j+1) := by unfold cut W.index; omega
theorem cut_top : Tendsto cut atTop atTop := tendsto_atTop_mono
  (fun j => show j ≤ cut j by rw [cut_eq]; omega) tendsto_id

theorem phase (j : ℕ) : (fast j : ℝ) * mesh (cut j) = (2*Real.pi - mesh (cut j))/32 := by
  unfold fast mesh
  rw [cut_eq]
  push_cast
  field_simp
  ring

theorem phase_limit :
    Tendsto (fun j => (fast j : ℝ) * mesh (cut j)) atTop (𝓝 (Real.pi/16)) := by
  simp_rw [phase]
  convert (tendsto_const_nhds (x:=2*Real.pi) |>.sub (mesh_zero.comp cut_top)).div_const 32 using 2
  ring

def coefficient := 2 * sin (Real.pi/16)^2

theorem coefficient_pos : 0 < coefficient := by
  have hp := Real.pi_pos
  have h := Real.sin_pos_of_pos_of_lt_pi (x:=Real.pi/16) (by linarith) (by linarith)
  unfold coefficient
  positivity

theorem fast_rate :
    Tendsto (fun j => mesh (cut j)^2 * factor (cut j) (fast j)) atTop (𝓝 coefficient) := by
  have h := Real.continuous_sin.continuousAt.tendsto.comp phase_limit
  have g := Real.continuous_sin.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=(8:ℝ))).mul phase_limit)
  convert ((tendsto_const_nhds (x:=(2:ℝ))).mul (h.pow 2)).mul g using 1
  · funext j
    simp only [Function.comp_apply, factor,symbol,mul_assoc]
    have hm := (mesh_pos (cut j)).ne'
    field_simp
  · rw [show 8 * (Real.pi / 16) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    rfl

theorem fast_limit :
    Tendsto (fun j => factor (cut j) (fast j)) atTop atTop := by
  have h : Tendsto (fun j => mesh (cut j)^2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j => sq_pos_of_pos (mesh_pos _)⟩
    simpa using (mesh_zero.comp cut_top).pow 2
  refine (fast_rate.pos_mul_atTop coefficient_pos (tendsto_inv_nhdsGT_zero.comp h)).congr
    (fun j => ?_)
  simp only [Function.comp_apply]
  have hm := (mesh_pos (cut j)).ne'
  field_simp

#print axioms fixed_rate
#print axioms fixed_limit
#print axioms cut_top
#print axioms phase_limit
#print axioms coefficient_pos
#print axioms fast_rate
#print axioms fast_limit

end ADM.Split.AxialLie
