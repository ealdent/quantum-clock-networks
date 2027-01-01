import TorusFluctODE

/-! # Two real entries and the parameter-free elapsed-shear calibration -/
noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter Set
open scoped Topology Uniformity ComplexConjugate
set_option maxHeartbeats 500000
variable {a T h t s ε δ : ℝ} {R : Family}

abbrev Table := ℕ → ℕ → ℝ → ℂ

def entries (F : Table) (t : ℝ) : ℝ × ℝ :=
  ((F 0 0 t).re,(F 0 1 t).im)

def readPair (R : Family) (h t : ℝ) := entries (R h) t

def recover (p : ℝ × ℝ) := Real.sqrt 2 * p.2 / p.1^3

def signal (R : Family) (h t : ℝ) := recover (readPair R h t)

def decode (a : ℝ) (p : ℝ × ℝ) := - Real.log (1 - 3 * recover p / a) / 3

theorem solution_re00 (a t : ℝ) :
    (solution a 0 0 t).re = (Real.sqrt (1 + elapsed a t ^ 2))⁻¹ := by
  rw [solution_zero_zero,Complex.ofReal_re]

theorem solution_re_pos (a t : ℝ) : 0 < (entries (solution a) t).1 := by
  rw [entries]
  dsimp only
  rw [solution_re00]
  positivity

theorem b_normalized : Real.sqrt 2 * b 0 = 1 := by
  norm_num [b,mul_div_assoc',Real.mul_self_sqrt]

theorem solution_relation (a t : ℝ) :
    Real.sqrt 2 * (solution a 0 1 t).im = elapsed a t * (solution a 0 0 t).re^3 := by
  rw [solution_im01,solution_re00,← mul_assoc,b_normalized,one_mul]
  have hp : 0 ≤ 1 + elapsed a t ^ 2 := by positivity
  rw [show (1 + elapsed a t ^ 2) * Real.sqrt (1 + elapsed a t ^ 2) =
    Real.sqrt (1 + elapsed a t ^ 2) ^ 3 by rw [pow_succ _ 2,Real.sq_sqrt hp],inv_pow,div_eq_mul_inv]

theorem recover_solution (a t : ℝ) : recover (entries (solution a) t) = elapsed a t := by
  change Real.sqrt 2 * (solution a 0 1 t).im / (solution a 0 0 t).re^3 = _
  rw [solution_relation]
  exact mul_div_cancel_right₀ _ (pow_ne_zero 3 (solution_re_pos a t).ne')

theorem decode_argument (ha : a ≠ 0) (t : ℝ) :
    1 - 3 * recover (entries (solution a) t) / a = Real.exp (-(3*t)) := by
  rw [recover_solution,elapsed]
  field_simp
  ring

theorem decode_solution (ha : a ≠ 0) (t : ℝ) : decode a (entries (solution a) t) = t := by
  rw [decode,decode_argument ha,Real.log_exp]
  ring

theorem recover_continuous {p : ℝ × ℝ} (h : 0 < p.1) : ContinuousAt recover p :=
  (continuousAt_const.mul continuousAt_snd).div (continuousAt_fst.pow 3) (pow_ne_zero _ h.ne')

theorem decode_continuous (ha : a ≠ 0) (t : ℝ) :
    ContinuousAt (decode a) (entries (solution a) t) := by
  have h := (continuousAt_const (y:=(1:ℝ))).sub
    ((continuousAt_const (y:=(3:ℝ))).mul (recover_continuous (solution_re_pos a t)) |>.div_const a)
  exact ((h.log (by simpa only [decode_argument ha] using (Real.exp_pos (-(3*t))).ne')).neg).div_const 3

#print axioms solution_relation
#print axioms recover_solution
#print axioms decode_solution
#print axioms decode_continuous

end ADM.Quantum.Osgood.Fluct
