import Formal.ClockReservoirArray

/-!
Subtract a common origin from all energy labels. Use
that origin once in the output energy and the remaining
frequencies as the finite ladder spacings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {I : Type} [Fintype I] [DecidableEq I] (n : ℕ) [NeZero n]

open Monitor
variable (E : I → ℝ) (c : ℝ)
def fuel (x : Rack I n) := ∑ i, (E i - c) * position n (x i)
def collected (z : Rack I (n+1)) := c + ∑ i, (E i - c) * level (step n) (z i).val
def bank : Reference (Rack I n) where
  law := paint (fuel n E c)
  herm := paint_sym _
  state := reference n I
  normalized := normal n

omit [NeZero n] [Fintype I] in
theorem advance (i k : I) (x : Fin n) :
    level (step n) ((axis n i k) x).val =
      position n x + if i=k then (1:ℝ) else 0 := by
  by_cases a : i=k
  · simp [axis,a,rise,position,level];ring
  simp [axis,a,stay,position]

omit [NeZero n] in
theorem balance_energy (i : I) (x : Rack I n) :
    collected n E c (bundle (axis n i) x) = fuel n E c x + E i := by
  unfold collected fuel
  simp only [bundle,Function.Embedding.coeFn_mk,advance,mul_add,sum_add_distrib,mul_ite,
    mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]
  ring

omit [NeZero n] in
theorem carry (i : I) (x : Rack I n → ℂ) :
    shift n i (paint (fuel n E c) x) + (E i:ℂ) • shift n i x =
      paint (collected n E c) (shift n i x) := by
  funext z
  simp only [shift,scatter,paint_at,LinearMap.coe_mk,AddHom.coe_mk,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split
  next e =>
    subst z
    rw [balance_energy,Complex.ofReal_add,add_mul]
  simp

def supply : Shift E (bank n E c) (Rack I (n+1)) where
  out := paint (collected n E c)
  herm := paint_sym _
  move := shift n
  iso _ _ := scatter_iso _ _
  energy := carry n E c
  visibility := quality n
  low := (quality_iv n).1
  high := (quality_iv n).2
  overlap := overlap n

end ClockNetwork.Reservoir
