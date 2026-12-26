import Formal.ClockGroupedDiagonal

/-!
The shifted reference suppresses only cross terms between different
bands. Matrix elements within each band survive with factor one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Reservoir Selection Witness
variable {K : Operator X} {E : I → ℝ} {a : ℝ} (P : Bands K E)
variable {r : Reference Y} (T : Shift (fun i => a * E i) r Z)
variable (M : Operator X) (u : X → ℂ)
def meter := pullback (transfer P T) (joined M 0)

theorem reading :
    dot (product u r.state) (meter P T M (product u r.state)) =
      ∑ i, ∑ j, dot (P.part i u) (M (P.part j u)) *
        dot (T.move i r.state) (T.move j r.state) := by
  rw [meter,pull_form,on_product,dot_sum_left,map_sum]
  simp only [dot_sum_r,Universal.tensor_left,dot_product]

omit [DecidableEq I] in
theorem recombine : (∑ i, ∑ j, dot (P.part i u) (M (P.part j u))) = dot u (M u) := by
  have g (i : I) : (∑ j, dot (P.part i u) (M (P.part j u))) = dot (P.part i u) (M u) := by
    rw [← dot_sum_r,← map_sum,P.total]
  simp only [g,← dot_sum_left,P.total]

theorem attenuation :
    mean (meter P T M) (product u r.state) = T.visibility * mean M u +
      (1-T.visibility) * mean (pinch P M) u := by
  let b i j := dot (P.part i u) (M (P.part j u))
  have j (i k : I) : b i k * dot (T.move i r.state) (T.move k r.state) =
      (T.visibility:ℂ) * b i k +
        if i=k then ((1-T.visibility:ℝ):ℂ) * b i i else 0 := by
    rw [T.overlap]
    by_cases g : i=k <;> simp [g] <;> ring
  unfold mean
  rw [reading]
  dsimp [b] at j
  simp only [j,sum_add_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum,recombine,blocks,
    Complex.add_re,Complex.re_ofReal_mul]

end ClockNetwork.Grouped
