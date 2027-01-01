import ShapeFinite

/-! Spatially averaged and pointwise responses along the actual geometric
trajectory, for arbitrary simultaneous shifts and normal drift. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


variable {Z : ℝ → Q} {c : ℝ} {N : R} {X : Vec R} {t : ℝ}

theorem MovingAt.transport_clock (h : MovingAt Z c N X t) (hc : c ≠ 0) (hz : Regular (Z t)) :
    Variation (fun s => clock (rate c) (Z (t+s))) (chart.dir X (clock (rate c) (Z t)) + N) := by
  have hv := h.read metric.v
  have hf := h.read ShapeTime.fourth
  simp only [read_v,move_v,drift_eq,scale_v] at hv
  rw [move_fourth,drift_eq,scale_fourth,add_zero] at hf
  have hv' := log_variation (d:=chart.dir X (logField (g (Z t)).v) + chart.div X +
      (2*rate c) • N) hv (by rw [add_zero]; exact g_positive _) (by
    intro x
    rw [add_zero,densityRate,map_add,map_add,dir_log (g_positive _)]
    simp only [map_add,map_mul,map_smul,smul_eq_mul,rate]
    have hp := (g_positive (Z t) x).ne'
    field_simp
    ring)
  have hf' := log_variation (d:=chart.dir X (logField (region.read (Z t) ShapeTime.fourth)) +
      (2:ℝ) • chart.div X) hf (by rw [add_zero]; exact hz) (by
    intro x
    rw [add_zero,map_add,dir_log hz]
    simp only [map_add,map_mul,map_smul,smul_eq_mul,map_ofNat]
    have hp := (hz x).ne'
    field_simp)
  have v := ((hv'.smul 2).sub hf').smul (4 * rate c)⁻¹
  unfold clock
  rw [dir_real,Electric.Chart.dir_sub,dir_real]
  convert v using 1
  apply eval_ext
  intro x
  simp only [map_add,map_sub,map_smul,smul_eq_mul]
  have hr : rate c ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc) (by norm_num)
  field_simp
  ring

theorem MovingAt.transport_reference (h : MovingAt Z c N X t) (hz : Regular (Z t)) :
    Variation (fun s => reference (Z (t+s))) (Half.rate (1/2) X (reference (Z t))) := by
  let F := fun s => region.read (Z (t+s)) ShapeTime.fourth
  have h0 : F 0 = region.read (Z t) ShapeTime.fourth := by simp only [F,add_zero]
  have p : Positive (F 0) := by rw [h0]; exact hz
  have v : Variation F (Half.rate 2 X (F 0)) := by
    rw [h0]
    have hf := h.read ShapeTime.fourth
    rw [move_fourth,drift_eq,scale_fourth,add_zero] at hf
    convert hf using 1
    rw [Half.rate]
    apply eval_ext
    intro x
    simp only [map_add,map_smul,map_mul,map_ofNat,smul_eq_mul]
    ring
  have d := root_rate X (2/2) (root_rate X 2 v p) (root_pos p)
  rw [h0,show (2/2/2 : ℝ) = 1/2 by norm_num] at d
  exact d

#print axioms MovingAt.transport_clock
#print axioms MovingAt.transport_reference
end ADM.Quantum.ShapeTime
