import Formal.ClockLampDecisionPool

/-!
Every refinement of the reported time can only improve the
optimal score. Forgetting time completely leaves pure chance
when both lamp marginals agree.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDecision
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial
variable {A B : Type} [Fintype A] [Fintype B]

theorem compose {C : Type} [Fintype C] (f : A → B) (g : B → C) (δ : A → ℝ) :
    merge (g ∘ f) δ = merge g (merge f δ) := by
  funext c
  unfold merge
  rw [sum_filter,sum_filter (p:=fun j => g j = c)]
  simp only [Function.comp_apply]
  rw [← sum_fiberwise univ f (fun i => if g (f i) = c then δ i else 0)]
  refine sum_congr rfl fun b _ => ?_
  by_cases k : g b = c
  · rw [if_pos k]
    exact sum_congr rfl fun i d => by rw [(mem_filter.mp d).2,if_pos k]
  rw [if_neg k]
  exact sum_eq_zero fun i d => by rw [(mem_filter.mp d).2,if_neg k]

theorem refine_time {C : Type} [Fintype C] (f : A → B) (g : B → C) (δ : A → ℝ) :
    value (merge (g ∘ f) δ) ≤ value (merge f δ) := by
  rw [compose]
  exact loses _ _

omit [Fintype B] in
theorem blind (p n : Results A) (h : ∑ i, p i 0 = ∑ i, n i 0) :
    value (merge (fun _ : A => ()) (diff p n)) = 1/2 := by
  simp [value,merge,diff,sum_sub_distrib,h]

end ClockNetwork.LampDecision
