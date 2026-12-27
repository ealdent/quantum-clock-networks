import Formal.ClockMeterBound

/-!
An all-outcome measurement on two modes with uniform treatment
of their orthogonal complement. Its quadratic form is a sum of a
squared amplitude and the residual weight.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
variable {n : ℕ} [NeZero n]
variable (M : Modes X) (t : ZMod n) (u v w : X → ℂ)
def pairForm (M : Modes X) (t : ZMod n) (u v : X → ℂ) :=
  (dot u v + phase false t * (dot u M.g * dot M.h v)
    + conj (phase false t) * (dot u M.h * dot M.g v))/(n:ℂ)

theorem pair_adjoint : conj (pairForm M t u v) = pairForm M t v u := by
  simp only [pairForm,map_div₀,map_natCast,map_add,map_mul,dual,starRingEnd_self_apply]
  ring

theorem pair_linear (a b : ℂ) :
    pairForm M t u (fun x => a*v x+b*w x) = a*pairForm M t u v + b*pairForm M t u w := by
  simp only [pairForm,linear_dot]
  ring

theorem pair_probability :
    (pairForm M t u u).re =
    (weight u + response M u (phase false t))/(n:ℝ) := by
  have k := Complex.add_conj (conj (phase false t) * (dot M.g u * conj (dot M.h u)))
  have z : pairForm M t u u =
      ↑((weight u + response M u (phase false t))/(n:ℝ)) := by
    simp only [map_mul,dual,starRingEnd_self_apply,Complex.ofReal_mul,Complex.ofReal_ofNat] at k
    rw [pairForm,dot_self,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_add,
      response,Complex.ofReal_mul,Complex.ofReal_ofNat,dual]
    congr 1
    linear_combination k
  rw [z,Complex.ofReal_re]

theorem pair_positive : 0 ≤ (pairForm M t u u).re := by
  rw [pair_probability,← reads]
  apply div_nonneg _ (by positivity)
  have k : 0 ≤ prob M u (phase false t) := div_nonneg (Complex.normSq_nonneg _) (by norm_num)
  linarith [keeps M u (phase false t) (phase_unit ..)]

variable [Fact (2 < n)]

theorem pair_complete : (∑ t : ZMod n, pairForm M t u v) = dot u v := by
  simp only [pairForm,← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ZMod.card,← sum_mul,← map_sum,phase_total,map_zero,zero_mul,add_zero]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)]

def interferometer (n : ℕ) [NeZero n] [Fact (2 < n)] (M : Modes X) : Meter n X where
  effect := pairForm M
  adjoint := pair_adjoint M
  linear := pair_linear M
  nonneg := pair_positive M
  total u v := pair_complete M u v

end ClockNetwork.Resonance
