import Formal.ClockCommonOrbit

/-!
The conditional states of a reversal-symmetric source and a
conjugation-invariant effect have two equal excited populations
and conjugate transition elements. Parametrize this sector without
any convention for normalizing an outcome.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

def branch (g h : X → ℂ) (a d z : ℂ) : Twin X := fun x y =>
    (a * projector g g x y + d * projector h h x y) +
    (z * projector g h x y + conj z * projector h g x y)

def mirror (g : X → ℂ) (M : Modes X) (a d z : ℂ) : Twin X := fun x y =>
    branch g M.g a d z x y + branch g M.h a d (conj z) x y

theorem branch_entry (u v g h : X → ℂ) (a d z : ℂ) :
    element u v (branch g h a d z) = a*(dot u g*dot g v) + d*(dot u h*dot h v) +
      (z*(dot u g*dot h v) + conj z*(dot u h*dot g v)) := by
  have k : branch g h a d z = fun x y =>
      1*(a*projector g g x y + d*projector h h x y) +
      1*(z*projector g h x y + conj z*projector h g x y) := by
    funext x y
    rw [one_mul,one_mul]; rfl
  rw [k,pair_element,pair_element,pair_element,one_mul,one_mul,pure_element,
    pure_element,pure_element,pure_element]

variable (g : X → ℂ) (M : Modes X) (a d z : ℂ)
variable (k : weight g = 1) (l : dot g M.g = 0) (h : dot g M.h = 0)
include k l h
theorem extract :
    element g g (mirror g M a d z) = 2*a ∧
    element M.g M.g (mirror g M a d z) = d ∧
    element g M.g (mirror g M a d z) = z ∧
    element g M.h (mirror g M a d z) = conj z := by
  have x : dot M.g g = 0 := by rw [← dual,l,map_zero]
  have y : dot M.h g = 0 := by rw [← dual,h,map_zero]
  have m : mirror g M a d z = fun i j =>
      1*branch g M.g a d z i j + 1*branch g M.h a d (conj z) i j := by
    funext i j; rw [one_mul,one_mul]; rfl
  rw [m]
  simp only [pair_element]
  simp only [branch_entry,dot_self,k,l,h,x,y,M.distinct,disjoint M,
    M.low,M.high,Complex.ofReal_one,mul_one,one_mul,mul_zero,zero_add,add_zero,
    two_mul,and_self]

def Meter.RealEffects {n : ℕ} [NeZero n] (P : Meter n X) :=
  ∀ t u v, P.effect t (fun x => conj (u x)) (fun x => conj (v x)) = conj (P.effect t u v)

end ClockNetwork.Resonance
