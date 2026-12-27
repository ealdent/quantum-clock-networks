import Formal.ClockReservoirUniversal

/-!
Convert the corrected probabilities back into the meter
interface of the local observer. The fallback answer is
uniform over the original set of outcomes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection Flag
variable (n : ℕ) [NeZero n] {m : ℕ} [NeZero m] (Q : Meter m (Flag.Window d))
def diluted : Meter m (Window d) where
  effect k u v := (signal (quality n) m:ℂ)*Q.effect k u v +
    (dust (quality n) m:ℂ)*dot u v
  adjoint k u v := by
    rw [map_add,map_mul,map_mul,Q.adjoint,Complex.conj_ofReal,Complex.conj_ofReal,dual]
  linear k u v w a b := by
    have f : dot u (fun j => a*v j+b*w j) = a*dot u v+b*dot u w := by
      change dot u (a • v + b • w) = _
      rw [dot_add_r,dot_scale_r,dot_scale_r]
    rw [Q.linear,f]
    ring
  nonneg k u := by
    rw [Complex.add_re,dot_self,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re]
    exact add_nonneg (mul_nonneg (signal_iv _ (quality_iv n).1 (quality_iv n).2).1 (Q.nonneg ..))
      (mul_nonneg (dust_nn _ (quality_iv n).2) (weight_nn _))
  total u v := by
    simp only [sum_add_distrib,← mul_sum,Q.total,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    have e := congrArg Complex.ofReal (balance (m:=m) _ (quality_iv n).2)
    simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one] at e
    rw [← mul_assoc,← add_mul,mul_comm (dust (quality n) m:ℂ),e,one_mul]

theorem diluted_effect (k : ZMod m) : effect (diluted n Q) k = mixed m (quality n) (effect Q k) := by
  apply LinearMap.ext
  intro u
  apply Apparatus.equal
  intro v
  rw [Flag.form,mixed,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    Module.End.one_apply,dot_add_r,dot_scale_r,dot_scale_r,Flag.form]
  rfl

omit [Fintype X] in
theorem diluted_lift (k : ZMod m) :
    lift (effect (diluted n Q) k) X = mixed m (quality n) (lift (effect Q k) X) := by
  rw [diluted_effect]
  rfl

end ClockNetwork.Reservoir
