import ShapeMoving

/-! Transport through finite spatial motion and normal conformal drift.
A ratio is used so that the argument applies before proving regularity. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


variable {Z : ℝ → Q} {c : ℝ} {N : R} {X : Vec R} {t : ℝ} {x : ℝ → Point}

theorem MovingAt.volume (h : MovingAt Z c N X t) (hx : HasDerivAt x (-vector X (x t)) t) :
    HasDerivAt (fun s => eval (x s) (g (Z s)).v)
      ((eval (x t) (chart.div X) + 2 * rate c * eval (x t) N) * eval (x t) (g (Z t)).v) t := by
  have hv := h.read metric.v
  simp only [read_v,move_v,drift_eq,scale_v] at hv
  convert moving_derivative (F:=fun s => (g (Z s)).v) hv hx using 1
  simp only [densityRate,map_add,map_mul,map_smul,smul_eq_mul,rate]
  ring

theorem MovingAt.fourth (h : MovingAt Z c N X t) (hx : HasDerivAt x (-vector X (x t)) t) :
    HasDerivAt (fun s => eval (x s) (region.read (Z s) fourth))
      (2 * eval (x t) (chart.div X) * eval (x t) (region.read (Z t) fourth)) t := by
  have hv := h.read ShapeTime.fourth
  rw [move_fourth,drift_eq,scale_fourth,add_zero] at hv
  convert moving_derivative (F:=fun s => region.read (Z s) ShapeTime.fourth) hv hx using 1
  simp only [map_add,map_mul,map_ofNat]
  ring

def shapeRatio (z : Q) (y : Point) :=
  eval y (region.read z fourth) / eval y (g z).v ^ 2

theorem ratio_positive (z : Q) (y : Point) :
    0 < shapeRatio z y ↔ 0 < eval y (region.read z fourth) := by
  rw [shapeRatio,lt_div_iff₀ (pow_pos (g_positive z y) 2),zero_mul]

theorem clock_ratio_log (r : ℝ) {z : Q} (hz : Regular z) (y : Point) :
    eval y (clock r z) = -Real.log (shapeRatio z y) / (4*r) := by
  rw [clock_eval r hz,shapeRatio,Real.log_div (hz y).ne' (pow_ne_zero 2 (g_positive z y).ne'),
    Real.log_pow,Nat.cast_ofNat,neg_sub]

theorem MovingAt.ratio (h : MovingAt Z c N X t) (hx : HasDerivAt x (-vector X (x t)) t) :
    HasDerivAt (fun s => shapeRatio (Z s) (x s))
      (-4 * rate c * eval (x t) N * shapeRatio (Z t) (x t)) t := by
  have hp := (g_positive (Z t) (x t)).ne'
  have hd := (h.fourth hx).div ((h.volume hx).pow 2) (pow_ne_zero 2 hp)
  convert hd using 1
  simp only [shapeRatio,Nat.cast_ofNat,Pi.pow_apply]
  field_simp
  ring

theorem MovingAt.conserved {a : ℝ → ℝ} (h : MovingAt Z c N X t)
    (hx : HasDerivAt x (-vector X (x t)) t) (ha : HasDerivAt a (eval (x t) N) t) :
    HasDerivAt (fun s => shapeRatio (Z s) (x s) * Real.exp (4 * rate c * a s)) 0 t := by
  convert (h.ratio hx).mul ((ha.const_mul (4 * rate c)).exp) using 1
  ring

#print axioms MovingAt.volume
#print axioms MovingAt.fourth
#print axioms MovingAt.ratio
#print axioms MovingAt.conserved
end ADM.Quantum.ShapeTime
