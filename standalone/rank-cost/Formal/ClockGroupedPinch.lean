import Formal.ClockGroupedConserve

/-!
Keep only matrix elements within a common energy band. This
pinching respects the free Hamiltonian and measurement normalization.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Reservoir Selection Witness
variable {K : Operator X} {E : I → ℝ} (P : Bands K E)

variable (M : Operator X)
def pinch := ∑ i, P.part i * M * P.part i

theorem blocks (u v : X → ℂ) :
    dot u (pinch P M v) = ∑ i, dot (P.part i u) (M (P.part i v)) := by
  rw [pinch,Monitor.matrix_sum]
  exact sum_congr rfl fun i _ => by simp only [Module.End.mul_apply,P.herm i _ _]

theorem pinched (u : X → ℂ) :
    mean (pinch P M) u = ∑ i, mean M (P.part i u) := by
  simp only [mean,blocks,Complex.re_sum]

theorem whole (u v : X → ℂ) :
    ∑ i, dot (P.part i u) (P.part i v) = dot u v := by
  simp only [← P.herm _ _ _,P.idem,← dot_sum_r,P.total]

theorem mass (u : X → ℂ) :
    ∑ i, weight (P.part i u) = weight u := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← dot_self,whole]

theorem alongside (F : Operator X) (f : SymmetricOp F)
    (c : Commute F K) (b : Commute F M) : Commute F (pinch P M) := by
  exact Commute.sum_right _ _ _ fun i _ =>
    (((P.commute F f c i).symm.mul_right b).mul_right (P.commute F f c i).symm)

theorem kept {L : Type} [Fintype L] (Q : L → Operator X) (p : POVM Q) :
    POVM (fun k => pinch P (Q k)) := by
  apply assembled
  · intro k u v
    rw [← dual v (pinch P (Q k) u),blocks,blocks,map_sum]
    exact sum_congr rfl fun i _ => by rw [(p.1 k).herm,dual]
  · intro k u
    rw [pinched]
    exact sum_nonneg fun _ _ => (p.1 k).lower _
  intro u v
  simp only [blocks]
  rw [sum_comm]
  simp only [total_matrix Q p,whole]

end ClockNetwork.Grouped
