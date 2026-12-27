import Formal.ClockOnsetOrdering

/-!
Take an equal mixture with disjoint ordered times. The final
label has mass 1/1490 and every earlier label lies strictly
before the prescribed horizon.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
namespace Past
variable {A Y : Type} [Fintype A] [Fintype Y] {a t z : ℝ}
namespace Arrangement
variable (P : Arrangement a t z A Y)

def times := Sum.elim P.base.time P.D.readout.time

def probabilities := Sum.elim (fun i => P.base.prob i/2) (fun i => P.D.readout.prob i/2)

def rule : Rule levels a (A ⊕ Option Y) where
  time := P.times
  prob := P.probabilities
  positive i := by
    cases i with
    | inl j => exact half_pos (P.base.positive j)
    | inr j => exact half_pos (P.D.readout.positive j)
  total := by
    rw [Fintype.sum_sum_type]
    simp only [probabilities,Sum.elim_inl,Sum.elim_inr,← sum_div,P.base.total,P.D.readout.total]
    norm_num
  zero i j h := by
    rw [Fintype.sum_sum_type]
    simp only [times,probabilities,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_div,div_mul_eq_mul_div,
      ← sum_div,P.base.zero i j h,P.D.readout.zero i j h,zero_div,add_zero]

theorem anchor : P.rule.time (.inr none) = t ∧ P.rule.prob (.inr none) = 1/1490 := by
  refine ⟨rfl,?_⟩
  change (1/745:ℝ)/2 = 1/1490
  norm_num

theorem past (i : A ⊕ Option Y) (h : i ≠ .inr none) : P.rule.time i < z := by
  rcases i with i|(_|j)
  · exact P.last i
  · exact (h rfl).elim
  exact (P.first j).trans_le P.sep

theorem unique : Function.Injective P.rule.time := by
  have neq (i : A) (j : Option Y) : P.base.time i ≠ P.D.readout.time j := by
    cases j with
    | none => exact ((P.last i).trans_le P.order).ne
    | some l => exact ((P.first l).trans_le (P.middle i)).ne'
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (P.injective h)
  · exact (neq i j h).elim
  · exact (neq j i h.symm).elim
  exact congrArg Sum.inr (P.D.injective (fun l => (P.first l).trans_le
    (P.sep.trans P.order)) h)

end Arrangement

end Past

end ClockNetwork.Onset
