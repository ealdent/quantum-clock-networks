import Formal.ClockToleranceFull

/-!
The constructed probabilities on sharp histories reproduce
the full prescribed table. In particular the new commutator
estimate is tight for every symmetric rule.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y)
variable (r : Y → ℂ) (h : weight r = 1)
variable (M : Choice d → Operator (Space d X × Y)) (ε : ℝ)
variable (S : Scheme (n d)) (p q : Choice d)
include h in
theorem realizes :
    outcome L (detector S p X Y) r q = answerOf S p q := by
  rw [outcome,Apparatus.mean,detector,control_on_state,Apparatus.dot_product,dot_self,
    sharp_weight,Complex.ofReal_one,one_mul,coin,LinearMap.smul_apply,Module.End.one_apply,
    Selection.dot_scale_r,dot_self,h,Complex.ofReal_one,mul_one,Complex.ofReal_re]

include h in
theorem scored : success L r (fun p => detector S p X Y) = S.hit := by
  change avg (fun q => outcome L (detector S q X Y) r q) = _
  simp only [realizes L r h,answerOf,if_true,avg_const]

include d2 in
theorem charged : spend p (answerOf S p) = S.cost := by
  have g := positive_n d2
  have f : nearAvg p (answerOf S p) = S.near := by
    rw [nearAvg,row_value p _ _ (a_case S p) (b_case S p),nsmul_eq_mul,nsmul_eq_mul,
      size_rest,size_rest,div_eq_iff (by positivity)]
    ring
  have b : farAvg p (answerOf S p) = S.far := by
    have z := total_row d2 p (answerOf S p)
    rw [mass,show answerOf S p p = S.hit from if_pos rfl,f] at z
    apply mul_left_cancel₀ (by positivity : (n d)^2 ≠ 0)
    exact add_left_cancel (z.trans S.total.symm)
  rw [spend,f,b,show answerOf S p p = S.hit from if_pos rfl]
  rfl

include d2 h in
theorem exact_price {b : ℝ} (v : Witness.BoundedBy (residual L (detector S p X Y)) b) :
    price L S.cost ≤ b := by
  have j := necessary d2 L _ (sharp S p L) (effect S p) r h p v
  rw [show outcome L (detector S p X Y) r = answerOf S p from
    funext (realizes L r h S p),charged d2] at j
  exact j

end ClockNetwork.Tolerance
