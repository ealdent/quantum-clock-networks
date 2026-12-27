import Formal.ClockBlindCostExact

/-!
A single finite list of positive hidden steps already enforces the full interval minimum at all budgets. The list can be placed below any chosen short-step cap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindCost
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BlindFrame (oddPart plane localEntry rotated charge mid antisym)
open PortPoly (Lab Wins amplitude)
open LagMoment (Terms)
open PortRead (gain)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {i j k l n m a b : ℕ} {p q t u : ℝ}
variable {f g : ℝ → ℝ → ℝ} {F G : ℝ → ℝ → ℂ} {c z : ℂ} {x y : Lab}
variable {s w : Fin 3}
variable {d : I → Fin 3} {U V : I → Lab} {B : Finset I}
variable {R : Mat (I → Lab)} {M : Operator (I → Lab)}
open BlindStep (Reads Physical)
open PortCut (Ordered changes candidates)
open LagMoment (Scheme Keys gap)
variable {S T : Set ℝ}

variable {x₀ : ℝ} {xs : List ℝ}

theorem finite (d : Ordered (x₀::xs)) (b : t ∈ Set.Ioo (0:ℝ) π) :
    ∃ a : Fin (max 1 (4*changes x₀ xs-1)) → ℝ, (∀ j, a j ∈ Set.Ioc (0:ℝ) t) ∧
      ∀ n, (Reads (candidates (x₀::xs)) (Set.range a) n ↔ 4*changes x₀ xs+3 ≤ n) ∧
        (Physical (candidates (x₀::xs)) (Set.range a) n ↔ 4*changes x₀ xs+3 ≤ n) := by
  let K := 4*changes x₀ xs
  rw [show max 1 (4*changes x₀ xs-1) = ((K+2-3)/2)*2+1 by unfold K;omega]
  obtain ⟨a,r,h⟩ := exam d b (K+2)
  have v : Set.range a ⊆ Set.Ioo (0:ℝ) π := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(r i).1,(r i).2.trans_lt b.2⟩
  refine ⟨a,r,fun n => ?_⟩
  have g : Reads (candidates (x₀::xs)) (Set.range a) n → 4*changes x₀ xs+3 ≤ n := by
    rintro ⟨l,y,M,q,f⟩
    by_contra! e
    have z := h ⟨l,y.trans (by unfold K;omega),M,q,f⟩
    unfold K at z
    omega
  exact ⟨⟨g,fun k => BlindStep.forget (sufficient d v k)⟩,
    ⟨fun w => g (BlindStep.forget w),sufficient d v⟩⟩

theorem eleven (b : t ∈ Set.Ioo (0:ℝ) π) :
    ∃ a : Fin 11 → ℝ, (∀ j, a j ∈ Set.Ioc (0:ℝ) t) ∧
      ∀ n, (Reads (candidates [1/10,4/5,3/10,3/5]) (Set.range a) n ↔ 15 ≤ n) ∧
        (Physical (candidates [1/10,4/5,3/10,3/5]) (Set.range a) n ↔ 15 ≤ n) := by
  have d : Ordered [1/10,4/5,3/10,3/5] := by
    norm_num [PortCut.Ordered,PortCut.Active,PortCut.minor,min_def,List.pairwise_cons]
  have r := finite d b
  have e : PortCut.changes (1/10) [4/5,3/10,3/5] = 3 := by
    norm_num [PortCut.changes,PortCut.side]
  rw [e] at r
  exact r

end ClockNetwork.BlindCost
