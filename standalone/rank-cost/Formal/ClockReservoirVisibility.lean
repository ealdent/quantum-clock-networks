import Formal.ClockReservoirPOVM

/-!
The reference reduces every coherence between distinct
basis indices by the same real factor. This equality
holds on arbitrary physical input vectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open scoped ComplexConjugate
variable (M : Operator I) (v : I → ℂ)
def term (i j : I) := conj (v i) * M (Meter.ket j) i * v j
def diagMean := ∑ i, Complex.normSq (v i) * mean M (Meter.ket i)

omit [DecidableEq I] in
theorem grid : dot v (M v) = ∑ i, ∑ j, term M v i j := by
  rw [dot]
  refine sum_congr rfl fun i _ => ?_
  rw [entries M,mul_sum]
  simp only [term,mul_assoc]

theorem on_grid (i : I) :
    (term M v i i).re = Complex.normSq (v i) * mean M (Meter.ket i) := by
  have a (w : I → ℂ) : dot (Meter.ket i) w = w i := by simp [dot,Meter.ket]
  rw [term,mean,a,mul_right_comm,← Complex.normSq_eq_conj_mul_self,Complex.re_ofReal_mul]

variable {H : Operator X} (B : Basis H I)
variable (r : Reference Y) (T : Shift B.energy r Z)
variable (u : X → ℂ)
theorem expand_reading :
    dot (product u r.state) (reading B r T M (product u r.state)) =
    ∑ i, ∑ j, term M (component B u) i j * dot (T.move i r.state) (T.move j r.state) := by
  rw [readout]
  simp_rw [grid]
  simp only [term,dot,deposit_product,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
  rw [map_mul]
  ring

theorem reduce :
    mean (reading B r T M) (product u r.state) =
      T.visibility * mean M (component B u) + (1-T.visibility) * diagMean M (component B u) := by
  have e (i j : I) : term M (component B u) i j * dot (T.move i r.state) (T.move j r.state) =
      (T.visibility:ℂ)*term M (component B u) i j +
        if i=j then ((1-T.visibility:ℝ):ℂ)*term M (component B u) i i else 0 := by
    rw [T.overlap]
    by_cases h : i=j <;> simp [h] <;> ring
  simp only [mean,expand_reading,e,sum_add_distrib,sum_ite_eq,mem_univ,if_true,
    ← mul_sum,Complex.add_re,Complex.re_ofReal_mul,← grid]
  rw [diagMean,Complex.re_sum]
  simp only [on_grid,mean]

end ClockNetwork.Reservoir
