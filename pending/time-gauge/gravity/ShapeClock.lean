import ShapeFrozen
import ShapeProfiles

/-! The local clock distinguishes all conformal metrics, modulo the
specified shape. Every smooth signed time profile occurs on the chart. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


theorem reference_shape {y z : Q} {f : R} (hf : Positive f) (h : (g y).q = f • (g z).q) :
    reference y = reference z := by rw [reference,reference,shape_fourth hf h]

/-- Used only on the chart Regular and with nonzero rate. -/
def clock (r : ℝ) (z : Q) : R :=
  (4*r)⁻¹ • ((2:ℝ) • logField (g z).v - logField (region.read z fourth))

theorem clock_eval (r : ℝ) {z : Q} (hz : Regular z) (x : Point) :
    eval x (clock r z) =
      (2 * Real.log (eval x (g z).v) - Real.log (eval x (region.read z fourth))) / (4*r) := by
  rw [clock,map_smul,map_sub,map_smul,log_eval (g_positive z),log_eval hz,
    smul_eq_mul,smul_eq_mul,div_eq_inv_mul]

theorem clock_ratio (r : ℝ) {z : Q} (hz : Regular z) (x : Point) :
    eval x (clock r z) = Real.log (eval x (sigma z) / eval x (reference z)) / r := by
  rw [clock_eval r hz,← sigma_square,← reference_fourth hz,map_pow,map_pow,
    Real.log_pow,Real.log_pow,Real.log_div (sigma_pos z x).ne' (reference_pos hz x).ne']
  push_cast
  ring

theorem log_stretch (r : ℝ) {z : Q} (hz : Regular z) (x : Point) :
    eval x (clock r z) =
      (Real.log (eval x (det (g z).q)) - Real.log (eval x (region.read z fourth))) / (4*r) := by
  rw [clock_eval r hz,← g_square,← sq,map_pow,Real.log_pow]
  norm_num

theorem clock_shape (r : ℝ) {y z : Q} (hz : Regular z) {f : R}
    (hf : Positive f) (h : (g y).q = f • (g z).q) :
    clock r y = clock r z + (3/(4*r)) • logField f := by
  have hy := (regular_iff hf h).mpr hz
  apply eval_ext
  intro x
  rw [map_add,map_smul,smul_eq_mul,log_stretch r hy,log_stretch r hz,h,
    shape_fourth hf h,det_mul,map_mul,map_pow,log_eval hf,
    Real.log_mul (pow_ne_zero 3 (hf x).ne') (show eval x (det (g z).q) ≠ 0 from ((admissible z).2.2.2 x).ne'),Real.log_pow]
  push_cast
  ring

theorem unique_metric {r : ℝ} (hr : r ≠ 0) {y z : Q} (hz : Regular z) {f : R}
    (hf : Positive f) (h : (g y).q = f • (g z).q) (ht : clock r y = clock r z) :
    (g y).q = (g z).q := by
  have he := clock_shape r hz hf h
  rw [ht] at he
  have h0 : (3/(4*r)) • logField f = 0 :=
    eval_ext fun x => by
      have hx := congrArg (eval x) he
      rw [map_add] at hx
      rw [map_zero]
      linarith
  have hf' : logField f = 0 := (smul_eq_zero.mp h0).resolve_left (div_ne_zero
    (by norm_num) (mul_ne_zero (by norm_num) hr))
  have ho : f = 1 := by
    apply eval_ext
    intro x
    have e := congrArg (eval x) hf'
    rw [log_eval hf,map_zero] at e
    rw [← Real.exp_log (hf x),e,Real.exp_zero,map_one]
  rw [h,ho,one_smul]

/-- A geometric change of scale on the actual metric at fixed scalar. -/
def run (r : ℝ) (z : Q) (T : R) : Q := conformal z (exp_pos ((4*r/3) • T))

theorem run_regular (r : ℝ) {z : Q} (hz : Regular z) (T : R) : Regular (run r z T) :=
  (regular_iff (y := run r z T) (z := z) (exp_pos ((4*r/3) • T)) rfl).mpr hz

theorem run_reference (r : ℝ) (z : Q) (T : R) : reference (run r z T) = reference z :=
  reference_shape (exp_pos ((4*r/3) • T)) rfl

theorem run_clock {r : ℝ} (hr : r ≠ 0) {z : Q} (hz : Regular z) (T : R) :
    clock r (run r z T) = clock r z + T := by
  rw [run,clock_shape r hz (exp_pos ((4*r/3) • T)) (conformal_q z _),log_exp,smul_smul,
    show 3/(4*r)*(4*r/3) = 1 by field_simp,one_smul]

theorem clock_onto {r : ℝ} (hr : r ≠ 0) (φ T : R) :
    ∃ z : Q, phi z = φ ∧ Regular z ∧ clock r z = T := by
  obtain ⟨z,hφ,hz⟩ := exists_regular φ
  refine ⟨run r z (T-clock r z),hφ,run_regular r hz _,?_⟩
  rw [run_clock hr hz,add_sub_cancel]

#print axioms reference_shape
#print axioms clock_ratio
#print axioms unique_metric
#print axioms run_clock
#print axioms clock_onto
end ADM.Quantum.ShapeTime
