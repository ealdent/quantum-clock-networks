import Formal.ClockModesExact

/-!
Both senses of travel have the same cyclic cost. Their phases are
conjugates and their first steps have opposite imaginary parts. The
clock can distinguish these signs only with a phase-sensitive test.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open scoped ComplexConjugate
open Real
def phase (back : Bool) (t : ZMod n) :=
  if back then conj (ZMod.stdAddChar t) else ZMod.stdAddChar t

variable (b : Bool) (t j : ZMod n)

omit [Fact (2 < n)] in
theorem phase_unit : Complex.normSq (phase b t) = 1 := by
  cases b <;> simp [phase,harmonic_unit]

omit [Fact (2 < n)] in
theorem phase_add : phase b (t+j) = phase b t * phase b j := by
  cases b <;> simp [phase,AddChar.map_add_eq_mul]

omit [Fact (2 < n)] in
theorem phase_zero : phase b (0:ZMod n) = 1 := by
  cases b <;> simp [phase]

omit [Fact (2 < n)] in
theorem phase_conj : phase (!b) t = conj (phase b t) := by
  cases b <;> simp [phase]

omit [Fact (2 < n)] in
theorem phase_norm : phase b t * conj (phase b t) = 1 := by
  rw [Complex.mul_conj,phase_unit,Complex.ofReal_one]

omit [Fact (2 < n)] in
theorem phase_neg : phase b (-t) = conj (phase b t) := by
  have h := phase_norm b t
  have p := phase_add b t (-t)
  rw [add_neg_cancel,phase_zero] at p
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) (p.symm.trans h.symm)

omit [Fact (2 < n)] in
theorem phase_sub : phase b (t-j) = phase b t * conj (phase b j) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

theorem phase_total : ∑ t : ZMod n, phase b t = 0 := by
  cases b <;> simp [phase,← map_sum,first_sum]

theorem phase_cost :
    2 - conj (phase b (1:ZMod n)) - phase b (1:ZMod n) = (baseRate n : ℂ) := by
  have k : Complex.normSq (1-phase b (1:ZMod n)) = baseRate n := by
    cases b
    · exact first_chord
    change Complex.normSq (1-conj (ZMod.stdAddChar (1:ZMod n))) = _
    rw [← map_one (starRingEnd ℂ),← map_sub,Complex.normSq_conj,first_chord]
  rw [← k,← Complex.mul_conj,map_sub,map_one]
  linear_combination -phase_norm b (1:ZMod n)

theorem oscillation :
    (phase b t - phase b (t-1)) + (phase b t - phase b (t+1)) =
      baseRate n * phase b t := by
  rw [phase_sub,phase_add]
  linear_combination phase b t * phase_cost b (n:=n)

omit [Fact (2 < n)] in
theorem exponential : phase false t =
    Complex.exp (↑(2*π*(t.val/(n:ℝ))) * Complex.I) := by
  rw [phase,if_neg (by decide),ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,
    _root_.Circle.coe_exp]

theorem forward_im : 0 < (phase false (1:ZMod n)).im := by
  rw [exponential,one_val,Nat.cast_one,Complex.exp_ofReal_mul_I_im]
  have k : 2 < (n:ℝ) := by exact_mod_cast (Fact.out : 2 < n)
  have d := pi_pos
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  field_simp
  linarith

end ClockNetwork.Resonance
