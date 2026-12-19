import Formal.ClockPhaseBudget

/-!
Density matrices generated on the second ring by an arbitrary
first measurement. The two excited modes occur in different
members of the source mixture. There is no cross term between them.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
def sector (g : X → ℂ) (M : Modes X) (a b c z w : ℂ) : Twin X :=
  fun i j => branch g M.g a b z i j + branch g M.h 0 c w i j

theorem entries (g : X → ℂ) (M : Modes X) (a b c z w : ℂ)
    (k : weight g = 1) (l : dot g M.g = 0) (h : dot g M.h = 0) :
    let D := sector g M a b c z w
    element g g D = a ∧ element M.g M.g D = b ∧ element M.h M.h D = c ∧
    element g M.g D = z ∧ element g M.h D = w := by
  have x : dot M.g g = 0 := by rw [← dual,l,map_zero]
  have y : dot M.h g = 0 := by rw [← dual,h,map_zero]
  have m : sector g M a b c z w = fun i j =>
      1*branch g M.g a b z i j + 1*branch g M.h 0 c w i j := by
    funext i j; rw [one_mul,one_mul]; rfl
  rw [m]
  simp only [pair_element]
  simp only [branch_entry,dot_self,k,l,h,x,y,M.distinct,disjoint M,
    M.low,M.high,Complex.ofReal_one,mul_one,one_mul,mul_zero,zero_add,add_zero,and_self]

namespace Meter
variable {n : ℕ} [NeZero n] (P : Meter n X) (t : ZMod n)
variable (g h : X → ℂ) (a b c z w : ℂ)

theorem branch_probability : P.outcome t (branch g h a b z) =
    a*P.effect t g g + b*P.effect t h h +
      (z*P.effect t h g + conj z*P.effect t g h) := by
  have k : branch g h a b z = fun x y =>
      1*(a*projector g g x y + b*projector h h x y) +
      1*(z*projector g h x y + conj z*projector h g x y) := by
    funext x y; rw [one_mul,one_mul]; rfl
  rw [k,outcome_linear,outcome_linear,outcome_linear,one_mul,one_mul,pure,pure,pure,pure]

theorem sector_probability (M : Modes X) :
    (P.outcome t (sector g M a b c z w)).re =
      (a*P.effect t g g + b*P.effect t M.g M.g + c*P.effect t M.h M.h).re +
      2*(z*conj (P.effect t g M.g)).re + 2*(w*conj (P.effect t g M.h)).re := by
  have m : sector g M a b c z w = fun i j =>
      1*branch g M.g a b z i j + 1*branch g M.h 0 c w i j := by
    funext i j; rw [one_mul,one_mul]; rfl
  rw [m,outcome_linear,branch_probability,branch_probability,one_mul,one_mul,
    ← P.adjoint t g M.g,← P.adjoint t g M.h,zero_mul,zero_add]
  simp only [Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring
end Meter

end ClockNetwork.Resonance
