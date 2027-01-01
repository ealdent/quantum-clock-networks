import YamabeComparison

/-! Exact mixed evolution on the nonlocal chart. The normalization is
transported along the shift and the clock accumulates the lapse. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (MovingAt rate logField log_variation move_v drift_eq scale_v dir_log
  dir_real moving_derivative)

variable {X : ℝ → Vec R} {Z : ℝ → Q} {c : ℝ} {N : ℝ → R}

private theorem log_volume {n : R} {V : Vec R} {t : ℝ} (h : MovingAt Z c n V t) :
    Variation (fun s => logField (g (Z (t+s))).v)
      (chart.dir V (logField (g (Z t)).v) + chart.div V + (2*rate c) • n) := by
  have hv := h.read metric.v
  simp only [read_v,move_v,drift_eq,scale_v] at hv
  apply log_variation hv (by rw [add_zero]; exact g_positive _)
  intro x
  rw [add_zero,densityRate,map_add,map_add,dir_log (g_positive _)]
  simp only [map_add,map_mul,map_smul,smul_eq_mul,rate]
  have hp := (g_positive (Z t) x).ne'
  field_simp
  ring

theorem Drifts.admits (h : Drifts Z c N X) (hp : CompleteShift X) (hz : Admits (Z 0)) (t : ℝ) :
    Admits (Z t) := by
  obtain ⟨_,_,he⟩ := h.canonical hp hz
  exact (he t).1

theorem Drifts.transported (h : Drifts Z c N X) (hp : CompleteShift X) (hz : Admits (Z 0))
    (t : ℝ) : Variation (fun s => (g (Yamabe.canonical (Z (t+s)))).v)
      (densityRate chart (X t) (g (Yamabe.canonical (Z t))).v) := by
  obtain ⟨Y,hy,e⟩ := h.canonical hp hz
  simp only [show ∀ t, g (Yamabe.canonical (Z t)) = g (Y t) from fun t => (e t).2]
  exact hy.volume t

theorem Drifts.reference_rate (h : Drifts Z c N X) (hp : CompleteShift X) (hz : Admits (Z 0))
    (t : ℝ) : Variation (fun s => reference (Z (t+s)))
      (Half.rate (1/2) (X t) (reference (Z t))) := by
  obtain ⟨Y,hy,h0⟩ := hp.through 0 (Z 0)
  have hY : Admits (Y 0) := by rw [h0]; exact hz
  have e (s : ℝ) := (h.shape hp hy h0 s).reference_fixed (hy.admits hp.covers hp.carries hY s)
  simp only [e]
  exact hy.reference hp.covers hp.carries hY t

theorem Drifts.clock_rate (h : Drifts Z c N X) (hp : CompleteShift X) (hc : c ≠ 0)
    (hz : Admits (Z 0)) (t : ℝ) : Variation (fun s => clock (rate c) (Z (t+s)))
      (chart.dir (X t) (clock (rate c) (Z t)) + N t) := by
  obtain ⟨Y,hy,e⟩ := h.canonical hp hz
  have hd := ((log_volume (h t)).sub (log_volume (hy t))).smul (2*rate c)⁻¹
  simp only [clock_densities,dir_real,Electric.Chart.dir_sub,
    show ∀ t, g (Yamabe.canonical (Z t)) = g (Y t) from fun t => (e t).2]
  convert hd using 1
  apply eval_ext
  intro x
  simp only [smul_zero,add_zero,map_add,map_sub,map_smul,smul_eq_mul]
  have hr : rate c ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc) (by norm_num)
  field_simp
  ring

theorem Drifts.material_rate (h : Drifts Z c N X) (hp : CompleteShift X) (hc : c ≠ 0)
    (hz : Admits (Z 0)) {x : ℝ → Point} (hx : Traces X x) (t : ℝ) :
    HasDerivAt (fun s => eval (x s) (clock (rate c) (Z s))) (eval (x t) (N t)) t := by
  simpa only [map_add,add_sub_cancel_left] using
    moving_derivative (F:=fun s => clock (rate c) (Z s)) (h.clock_rate hp hc hz t) (hx t)

theorem Drifts.accumulated (h : Drifts Z c N X) (hp : CompleteShift X) (hc : c ≠ 0)
    (hz : Admits (Z 0)) {x : ℝ → Point} (hx : Traces X x) {a : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (eval (x t) (N t)) t) (s : ℝ) :
    eval (x s) (clock (rate c) (Z s)) =
      eval (x 0) (clock (rate c) (Z 0)) + (a s - a 0) := by
  let f (t : ℝ) := eval (x t) (clock (rate c) (Z t)) - a t
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    simpa only [f,sub_self] using (h.material_rate hp hc hz hx t).sub (ha t)
  have he : f s = f 0 := is_const_of_deriv_eq_zero
    (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0
  unfold f at he
  linarith

#print axioms Drifts.reference_rate
#print axioms Drifts.clock_rate
#print axioms Drifts.material_rate
#print axioms Drifts.accumulated
end ADM.Quantum.Yamabe
