import Formal.ClockMonitorTables

/-!
Coarse graining a finite POVM preserves positivity
and adds the event probabilities exactly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

open Apparatus
variable {D I : Type} [Fintype D]
variable (N : I → Operator D) (S : Finset I)

theorem matrix_sum (u v : D → ℂ) :
    dot u ((∑ i ∈ S, N i) v) = ∑ i ∈ S, dot u (N i v) := by
  rw [LinearMap.sum_apply,dot]
  simp only [dot,sum_apply,mul_sum]
  rw [sum_comm]

theorem mean_sum (u : D → ℂ) :
    mean (∑ i ∈ S, N i) u = ∑ i ∈ S, mean (N i) u := by
  simp only [mean,matrix_sum,Complex.re_sum]

theorem grouped_effect [Fintype I] (e : ∀ i, Effect (N i)) (n : ∑ i, N i = 1) :
    Effect (∑ i ∈ S, N i) := by
  constructor
  · intro u v
    rw [← dual v,matrix_sum,matrix_sum,map_sum]
    exact sum_congr rfl fun i _ => by rw [(e i).herm,dual]
  · intro u
    rw [mean_sum]
    exact sum_nonneg fun i _ => (e i).lower u
  intro u
  have g := sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => (e i).lower u)
  have a : mean (1:Operator D) u = weight u := by
    rw [mean,Module.End.one_apply,dot_self,Complex.ofReal_re]
  rw [← mean_sum,← mean_sum,n,a] at g
  exact g

end ClockNetwork.Monitor
