import Formal.ClockOrbitError

/-!
A finite POVM specified by its sesquilinear forms. Completeness
and positivity hold on the entire input space. No dilation theorem
is needed for the upper bound on simultaneous phase response.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

structure Meter (n : ℕ) (X : Type) [NeZero n] [Fintype X] where
  effect : ZMod n → (X → ℂ) → (X → ℂ) → ℂ
  adjoint : ∀ t u v, conj (effect t u v) = effect t v u
  linear : ∀ t u v w a b,
    effect t u (fun x => a*v x+b*w x) = a*effect t u v + b*effect t u w
  nonneg : ∀ t u, 0 ≤ (effect t u u).re
  total : ∀ u v, ∑ t, effect t u v = dot u v

namespace Meter

variable {n : ℕ} [NeZero n] (P : Meter n X)
variable (t : ZMod n) (u v w : X → ℂ)

theorem left (a b : ℂ) :
    P.effect t (fun x => a*v x+b*w x) u =
      conj a*P.effect t v u + conj b*P.effect t w u := by
  rw [← P.adjoint,P.linear,map_add,map_mul,map_mul,P.adjoint,P.adjoint]

def coefficient (u v : X → ℂ) := ∑ t, conj (phase false t) * P.effect t u v

theorem scale_coeff (a b : ℂ) :
    P.coefficient u (fun x => a*v x+b*w x) =
      a*P.coefficient u v + b*P.coefficient u w := by
  simp only [coefficient,mul_sum,← sum_add_distrib,P.linear]
  exact sum_congr rfl fun _ _ => by ring

theorem difference_test :
    P.effect t (fun x => v x - phase false t * u x) (fun x => v x - phase false t * u x) =
      P.effect t v v + P.effect t u u - conj (phase false t)*P.effect t u v -
        conj (conj (phase false t)*P.effect t u v) := by
  let a := phase false t
  have eq : (fun x => v x - a * u x) = fun x => (1:ℂ)*v x + (-a)*u x := by
    funext x; ring
  dsimp only [a] at eq
  rw [eq,P.left,P.linear,P.linear,map_one,map_neg,map_mul,starRingEnd_self_apply,P.adjoint]
  linear_combination P.effect t u u * phase_norm false t

theorem positive_test :
    2 * (P.coefficient u v).re ≤ weight v + weight u := by
  let g (t : ZMod n) x := v x - phase false t * u x
  have d := sum_nonneg (s:=univ) fun t _ => P.nonneg t (g t)
  unfold g at d
  simp only [P.difference_test,Complex.sub_re,Complex.add_re,Complex.conj_re,
    sum_sub_distrib,sum_add_distrib,← Complex.re_sum,P.total,dot_self,Complex.ofReal_re] at d
  unfold coefficient
  linarith

end Meter

end ClockNetwork.Resonance
