import Formal.ClockTwinWitness

/-!
The two projections of a row of the shared excitation have exchanged
coefficients. Forgetting a whole ring gives the equal mixture.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

variable (M : Modes X) (x y : X)

theorem express : share M.g M.h x = fun z => (half*M.h x)*M.g z + (half*M.g x)*M.h z := by
  funext z; unfold share; ring

theorem low_overlap : dot M.g (share M.g M.h x) = half * M.h x := by
  rw [express,linear_dot,dot_self,M.low,Complex.ofReal_one,M.distinct]; ring

theorem high_overlap : dot M.h (share M.g M.h x) = half * M.g x := by
  rw [express,linear_dot,dot_self,M.high,Complex.ofReal_one,disjoint]; ring

theorem shared_response (z : ℂ) :
    response M (share M.g M.h x) z = (conj z * (conj (M.g x) * M.h x)).re := by
  rw [response,low_overlap,high_overlap,map_mul (starRingEnd ℂ)]
  have h : conj z * (half * M.h x * (conj half * conj (M.g x))) =
      (conj z * (conj (M.g x) * M.h x)) / 2 := by
    linear_combination (conj z * (conj (M.g x) * M.h x)) * half_norm
  rw [h,Complex.div_ofNat_re]
  ring

theorem adjoint_linear (a b : ℂ) (f g v : X → ℂ) :
    dot (fun x => a*f x+b*g x) v = conj a*dot f v + conj b*dot g v := by
  rw [← dual,linear_dot,map_add,map_mul,map_mul,dual,dual]

theorem forgotten :
    dot (share M.g M.h x) (share M.g M.h y) =
      (conj (M.g x)*M.g y + conj (M.h x)*M.h y)/2 := by
  rw [express,adjoint_linear,low_overlap,high_overlap,map_mul,map_mul]
  linear_combination (conj (M.g x)*M.g y + conj (M.h x)*M.h y)*half_norm

end ClockNetwork.Resonance
