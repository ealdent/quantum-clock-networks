import YamabeNormalize

/-! Clock covariance and invariance of the normalized mean along flows. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (logField log_eval dir_log log_variation dir_real)

theorem clock_densities (r : ℝ) (z : Q) :
    clock r z = (2*r)⁻¹ • (logField (g z).v - logField (g (canonical z)).v) := by
  apply eval_ext
  intro x
  rw [clock_ratio,map_smul,map_sub,smul_eq_mul,log_eval (g_positive _),log_eval (g_positive _),
    ← ShapeTime.sigma_square,← reference_sq,map_pow,map_pow,Real.log_pow,Real.log_pow,
    Real.log_div (ShapeTime.sigma_pos z x).ne' (reference_pos z x).ne']
  push_cast
  ring

variable {X : ℝ → Vec R} {Z : ℝ → Q}

private theorem density_log {F : ℝ → R} {W : Vec R} {t : ℝ}
    (h : Variation (fun s => F (t+s)) (densityRate chart W (F t))) (hp : Positive (F t)) :
    Variation (fun s => logField (F (t+s))) (chart.dir W (logField (F t)) + chart.div W) := by
  apply log_variation h (by simpa only [add_zero] using hp)
  intro x
  rw [map_add,dir_log hp,add_zero,densityRate,map_add,map_mul]
  have hx := (hp x).ne'
  field_simp

theorem Moves.clock (h : Moves X Z) (hc : Covers X) (hf : Carries X) (hz : Admits (Z 0))
    (r t : ℝ) : Variation (fun s => clock r (Z (t+s))) (chart.dir (X t) (clock r (Z t))) := by
  have hd := density_log (F:=fun s => (g (Z s)).v) (h.volume t) (g_positive _)
  have hr := density_log (F:=fun s => (g (canonical (Z s))).v)
    (h.normalized_volume hc hf hz t) (g_positive _)
  have e := (hd.sub hr).smul (2*r)⁻¹
  simp only [clock_densities,dir_real,Electric.Chart.dir_sub]
  rwa [add_sub_add_right_eq_sub] at e

theorem Moves.clock_finite (h : Moves X Z) (hc : Covers X) (hf : Carries X) (hz : Admits (Z 0))
    {x : ℝ → Point} (hx : Traces X x) (r t : ℝ) :
    eval (x t) (Yamabe.clock r (Z t)) = eval (x 0) (Yamabe.clock r (Z 0)) :=
  advected_at (F:=fun s => Yamabe.clock r (Z s)) (h.clock hc hf hz r) hx t

theorem Moves.mean (h : Moves X Z) (hc : Covers X) (hf : Carries X) (hz : Admits (Z 0))
    (r t : ℝ) : reading r (Z t) = reading r (Z 0) := by
  simp only [reading,reference_sq]
  apply density_mean (F:=fun s => (g (canonical (Z s))).v * Yamabe.clock r (Z s)) (X:=X) _ t
  intro a
  have e := (h.normalized_volume hc hf hz a).mul (h.clock hc hf hz r a)
  simp only [add_zero] at e
  convert e using 1
  rw [densityRate,densityRate,Electric.Chart.dir_mul]
  ring

#print axioms Moves.clock
#print axioms Moves.clock_finite
#print axioms Moves.mean
end ADM.Quantum.Yamabe
