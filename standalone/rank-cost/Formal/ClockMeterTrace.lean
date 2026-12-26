import Formal.ClockBalancedMeter

/-!
Apply any finite readout to a density matrix or to one part of
a joint state. The same trace gives the two-reader probabilities
and the second-ring density conditional on a first-ring answer.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
namespace Meter
variable {n : ℕ} [NeZero n] (P : Meter n X)
variable (t : ZMod n) (g h : X → ℂ)

def ket (z x : X) : ℂ := if z = x then 1 else 0
def outcome (t : ZMod n) (D : Twin X) := ∑ z, P.effect t (ket z) (fun y => D y z)
def post (t : ZMod n) (w : Twin X) := fun y z =>
  P.effect t (fun x => w x z) (fun x => w x y)

theorem scaled (a : ℂ) :
    P.effect t g (fun x => a*h x) = a * P.effect t g h := by
  simpa only [zero_mul,add_zero] using P.linear t g h h a 0

theorem outcome_linear (a b : ℂ) (D E : Twin X) :
    P.outcome t (fun x y => a*D x y + b*E x y) =
      a * P.outcome t D + b * P.outcome t E := by
  simp only [outcome,P.linear,sum_add_distrib,← mul_sum]

theorem resolve (s : Finset X) :
    P.effect t (fun x => ∑ z ∈ s, g z*ket z x) h =
      ∑ z ∈ s, conj (g z)*P.effect t (ket z) h := by
  induction s using Finset.induction_on with
  | empty =>
    have k := P.left t h g g 0 0
    simpa using k
  | @insert z s k ih =>
    have a := P.left t h (ket z) (fun x => ∑ i ∈ s, g i*ket i x) (g z) 1
    rw [ih,map_one,one_mul] at a
    simpa only [sum_insert k,one_mul] using a

theorem pure : P.outcome t (projector g h) = P.effect t h g := by
  have k := P.resolve t h g univ
  have eq : (fun x => ∑ z, h z*ket z x) = h := by funext x; simp [ket]
  rw [eq] at k
  rw [k,outcome]
  refine sum_congr rfl fun z _ => ?_
  simp only [projector,mul_comm (g _),scaled]

theorem qubit (u : ℂ) :
    P.outcome t (state g h u) = (P.effect t g g + P.effect t h h +
      u * P.effect t h g + conj u * P.effect t g h)/2 := by
  let a := projector g g
  let b := projector h h
  let c := projector g h
  let d := projector h g
  have eq : state g h u = fun x y =>
      (1/2:ℂ)*(1*a x y+1*b x y) + (1/2:ℂ)*(u*c x y+conj u*d x y) := by
    funext x y; dsimp only [a,b,c,d,state]; ring
  rw [eq,outcome_linear,outcome_linear,outcome_linear]
  dsimp only [a,b,c,d]
  rw [pure,pure,pure,pure]; ring

theorem shared (y z : X) :
    P.post t (share g h) y z =
      (P.effect t g g * projector h h y z + P.effect t h h * projector g g y z +
       P.effect t g h * projector g h y z + P.effect t h g * projector h g y z)/2 := by
  have k (w : X) : (fun x => share g h x w) =
      fun x => (half*h w)*g x + (half*g w)*h x := by
    funext x; unfold share; ring
  rw [post,k,k,P.left,P.linear,P.linear]
  simp only [map_mul,projector]
  linear_combination (P.effect t g g * h y * conj (h z) + P.effect t h h * g y * conj (g z) +
    P.effect t g h * g y * conj (h z) + P.effect t h g * h y * conj (g z))*half_norm

end Meter

end ClockNetwork.Resonance
