import Frontiers.clock_record_time.extensions.Return

/-! An explicit optimal two-outcome instrument. A real rotation with
a fixed relative phase replaces any appeal to polar decompositions,
including at zero error. -/
namespace BinaryRecord
open Matrix
noncomputable section

def weights (a b : ℝ) : Bit := diagonal ![(a : ℂ), (b : ℂ)]

def turn (r q : ℝ) : Bit :=
  !![(r : ℂ), (1-Complex.I)*q; -(1+Complex.I)*q, (r : ℂ)]

theorem turn_unit {r q : ℝ} (h : r^2 + 2*q^2 = 1) :
    (turn r q)ᴴ * turn r q = 1 := by
  have e : (r : ℂ)^2 + 2*(q : ℂ)^2 = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn, Matrix.one_apply, mul_apply, Fin.sum_univ_two, Complex.star_def]
  · linear_combination e - (q : ℂ)^2 * Complex.I_sq
  · ring
  · ring
  · linear_combination e - (q : ℂ)^2 * Complex.I_sq

theorem turn_gram {r q : ℝ} (h : r^2 + 2*q^2 = 1) (a b : ℝ) :
    (turn r q * weights a b)ᴴ * (turn r q * weights a b) = weights (a^2) (b^2) := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (turn r q)ᴴ,
    turn_unit h, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [weights, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def] <;> ring

theorem turn_trace (r q a b : ℝ) :
    (turn r q * weights a b * G).trace =
      ((r * ((a+b)/2) + 2*q*((b-a)/8) : ℝ) : ℂ) := by
  simp only [trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply]
  norm_num [turn, G, weights]
  linear_combination ((a-b : ℂ) * q / 8) * Complex.I_sq

def scale (a b : ℝ) := Real.sqrt (((a+b)/2)^2 + 2*((b-a)/8)^2)

def optimal (a b : ℝ) : Bit :=
  turn (((a+b)/2)/scale a b) (((b-a)/8)/scale a b) * weights a b

theorem scale_sq (a b : ℝ) : scale a b ^ 2 = ((a+b)/2)^2 + 2*((b-a)/8)^2 :=
  Real.sq_sqrt (by positivity)

theorem scale_pos {a b : ℝ} (e : a^2 + b^2 = 1) : 0 < scale a b := by
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg (a+b)]

theorem optimal_gram {a b : ℝ} (e : a^2 + b^2 = 1) :
    (optimal a b)ᴴ * optimal a b = weights (a^2) (b^2) := by
  apply turn_gram
  have h := scale_pos e
  rw [div_pow _ (scale a b), div_pow _ (scale a b), ← mul_div_assoc, ← add_div, ← scale_sq, div_self (by positivity)]

theorem yield_sq {a b : ℝ} (e : a^2+b^2 = 1) :
    ‖(optimal a b * G).trace‖^2 = 9/32 + 7/16*(a*b) := by
  have h := scale_pos e
  have val : ((a+b)/2)/scale a b * ((a+b)/2) + 2*(((b-a)/8)/scale a b)*((b-a)/8) =
      scale a b := by
    rw [show ((a+b)/2)/scale a b * ((a+b)/2) + 2*(((b-a)/8)/scale a b)*((b-a)/8) =
        (((a+b)/2)^2 + 2*((b-a)/8)^2)/scale a b by ring, ← scale_sq, sq, mul_div_cancel_right₀ _ h.ne']
  rw [optimal, turn_trace, val, Complex.norm_real, Real.norm_eq_abs, sq_abs, scale_sq]
  linear_combination (9/32)*e

theorem optimal_pair {a b : ℝ} (e : a^2 + b^2 = 1) :
    Channel (optimal a b) (optimal b a) ∧ error (optimal a b) (optimal b a) = b^2 := by
  have g : b^2+a^2=1 := (add_comm _ _).trans e
  simp only [Channel, error, prob, optimal_gram e, optimal_gram g]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [weights]
    · exact_mod_cast e
    · exact_mod_cast g
  · simp only [weights, diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_re]
    ring

theorem exact_bit {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K L : Bit, Channel K L ∧ error K L = e ∧
      1 - (‖(K*G).trace‖^2 + ‖(L*G).trace‖^2) = loss e := by
  let a := Real.sqrt (1-e)
  let b := Real.sqrt e
  have t : b^2 = e := Real.sq_sqrt he.1
  have g : a^2 + b^2 = 1 := by rw [t, show a^2 = 1-e from Real.sq_sqrt (sub_nonneg.mpr he.2)]; ring
  obtain ⟨channel,err⟩ := optimal_pair g
  refine ⟨_,_,channel,err.trans t,?_⟩
  rw [yield_sq g, yield_sq ((add_comm _ _).trans g), loss, Real.sqrt_mul he.1]
  dsimp [a,b]
  ring

end
end BinaryRecord
