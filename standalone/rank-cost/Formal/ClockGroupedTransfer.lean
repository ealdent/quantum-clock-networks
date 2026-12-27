import Formal.ClockGroupedInner

/-!
Shift the reference once per occupied energy. Vectors at identical
energy are transported by the same isometry regardless of multiplicity.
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

def transfer : Offset.Map (X × Y) (X × Z) :=
  ∑ i, visit (P.part i) (T.move i)

theorem on_product (u : X → ℂ) (v : Y → ℂ) :
    transfer P T (product u v) = ∑ i, product (P.part i u) (T.move i v) := by
  simp only [transfer,LinearMap.sum_apply,visit_product]

variable (s : SymmetricOp K)
include s
theorem transfer_dot (u v : X × Y → ℂ) :
    dot (transfer P T u) (transfer P T v) = dot u v := by
  apply extend_dot
  intro x y g h
  rw [on_product,on_product,dot_sum_left,dot_product]
  have m (i : I) :
      (∑ j, dot (product (P.part i x) (T.move i g))
        (product (P.part j y) (T.move j h))) = dot x (P.part i y) * dot g h := by
    rw [sum_eq_single i]
    · rw [dot_product,← P.herm i,P.idem,mixed_form _ (T.iso i)]
    · intro j _ e
      rw [dot_product,← P.herm i,P.split s,if_neg (Ne.symm e)]
      simp [dot]
    simp
  calc
    _ = ∑ i, dot x (P.part i y) * dot g h := by
      refine sum_congr rfl fun i _ => ?_
      rw [dot_sum_r]
      exact m i
    _ = _ := by rw [← sum_mul,← dot_sum_r,P.total]

theorem isometry (u : X × Y → ℂ) : weight (transfer P T u) = weight u := by
  apply Complex.ofReal_injective
  rw [← dot_self,transfer_dot P T s,dot_self]

end ClockNetwork.Grouped
