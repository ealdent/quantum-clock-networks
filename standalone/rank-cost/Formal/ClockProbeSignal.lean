import Formal.ClockProbeBound

/-!
Two quadratures on a small neighborhood. The coefficient on the
centered wall flag is tuned to the mode spacing. A uniform background
keeps all outcomes positive without any success condition.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Readout

def detector (t : ZMod n) (u v : Wave n q) :=
  (spacing n:ℂ) * (phase false t).re * centered u v +
    Complex.I * (phase false t).im * exchange u v
def rangeCost (n : ℕ) [NeZero n] [Fact (2 < n)] := spacing n + 2

theorem cost_pos : 0 < rangeCost n := add_pos spacing_pos (by norm_num)

variable (t : ZMod n) (u v w : Wave n q)

theorem detector_adjoint : conj (detector t u v) = detector t v u := by
  simp only [detector,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
    centered,map_sub,map_div₀,map_natCast,dual,site_adjoint,exchange_adjoint]
  ring

theorem detector_linear (a b : ℂ) :
    detector t u (fun x => a*v x + b*w x) = a*detector t u v + b*detector t u w := by
  simp only [detector,centered,site_linear,linear_dot,exchange_linear]; ring

theorem detector_sum : (∑ t, detector t u v) = 0 := by
  simp only [detector,sum_add_distrib,← sum_mul,← mul_sum,← Complex.ofReal_sum,
    ← Complex.re_sum,← Complex.im_sum,phase_total,Complex.zero_re,Complex.zero_im,
    Complex.ofReal_zero,mul_zero,zero_mul,zero_add]

theorem detector_bound : ‖detector t u u‖ ≤ rangeCost n * weight u := by
  have p := spacing_pos (n:=n)
  have k : ‖phase false t‖ = 1 := by
    have v := phase_unit false t
    rw [Complex.normSq_eq_norm_sq] at v
    nlinarith [norm_nonneg (phase false t)]
  have a := Complex.abs_re_le_norm (phase false t)
  have b := Complex.abs_im_le_norm (phase false t)
  rw [k] at a b
  rw [detector,rangeCost,add_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos p]
    exact mul_le_mul (mul_le_of_le_one_right p.le a) (centered_bound _) (norm_nonneg _) p.le
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) b).trans (exchange_bound u)

def localForm (t : ZMod n) (u v : Wave n q) :=
  (dot u v + detector t u v / rangeCost n)/n

theorem local_positive : 0 ≤ (localForm t u u).re := by
  have h := detector_bound t u
  have p := cost_pos (n:=n)
  have k : -(rangeCost n * weight u) ≤ (detector t u u).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  rw [localForm,dot_self,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.add_re,
    Complex.ofReal_re,Complex.div_ofReal_re]
  apply div_nonneg _ (Nat.cast_nonneg _)
  rw [← neg_le_iff_add_nonneg',le_div_iff₀ p]
  linarith

end ClockNetwork.Resonance
