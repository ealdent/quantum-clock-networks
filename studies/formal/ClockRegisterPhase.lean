import Formal.ClockExpansion

/-!
Orthogonal samples of the discrete Fourier clock. We use
both signs so the two banks can have opposite energy slopes
and the same increasing time labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
def amp (d : ℕ) := (((Real.sqrt d):ℝ):ℂ)⁻¹
def four (t k : ZMod d) := amp d * phase false (t*k)

theorem amp_real (d : ℕ) : conj (amp d) = amp d := by
  rw [amp,map_inv₀,Complex.conj_ofReal]

omit [NeZero d] in
theorem amp_norm : amp d * amp d = 1 / (d:ℂ) := by
  rw [amp,← mul_inv,← Complex.ofReal_mul,← sq,Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast,one_div]

omit [NeZero d] in
theorem amp_unit : Complex.normSq (amp d) = 1 / (d:ℝ) := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj,amp_real,amp_norm,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_one]

variable (t j k : ZMod d)

theorem four_neg : four (-t) k = conj (four t k) := by
  rw [four,neg_mul,phase_neg,four,map_mul,amp_real]

theorem four_flip : four t k = four k t := by rw [four,mul_comm t,four]

theorem four_unit : Complex.normSq (four t k) = 1 / (d:ℝ) := by
  rw [four,map_mul,phase_unit,mul_one,amp_unit]

theorem four_orth : dot (four t) (four j) = if t = j then 1 else 0 := by
  have h (r : ZMod d) : conj (four t r) * four j r =
      (1/(d:ℂ))*ZMod.stdAddChar ((j-t)*r) := by
    change conj (amp d * ZMod.stdAddChar (t*r)) * (amp d * ZMod.stdAddChar (j*r)) = _
    rw [mul_comm,Circle.harmonic_pair,amp_real,amp_norm]
  rw [dot]
  simp only [h,← mul_sum,Circle.harmonic_sum,sub_eq_zero]
  by_cases a : t = j
  · rw [if_pos a.symm,if_pos a,one_div,inv_mul_cancel₀ (by exact_mod_cast NeZero.ne d)]
  rw [if_neg a,if_neg (Ne.symm a),mul_zero]

def direct (B : Family (ZMod d) X) : Family (ZMod d) X where
  vec t := expand B.vec (four t)
  orth i j := by rw [B.coordinates,four_orth]

def inverse (B : Family (ZMod d) X) : Family (ZMod d) X where
  vec t := expand B.vec (four (-t))
  orth i j := by simp only [B.coordinates,four_orth,neg_inj]

theorem direct_component (B : Family (ZMod d) X) :
    dot ((direct B).vec t) (B.vec k) = conj (four t k) := by
  rw [← dual]
  exact congrArg _ (B.component _ _)

theorem inverse_component (B : Family (ZMod d) X) :
    dot ((inverse B).vec t) (B.vec k) = four t k := by
  change dot ((direct B).vec (-t)) _ = _
  rw [direct_component,four_neg,starRingEnd_self_apply]

end ClockNetwork.Register
