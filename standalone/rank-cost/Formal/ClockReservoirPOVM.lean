import Formal.ClockReservoirRead

/-!
A measurement here is one family of positive effects
adding to identity. Normalization is preserved both by
an isometric pullback and by the energy transfer.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Witness
variable {K : Type} [Fintype K]
def POVM (M : K → Operator X) := (∀ k, Effect (M k)) ∧ ∑ k, M k = 1

variable (M : K → Operator X)
theorem assembled (s : ∀ k, SymmetricOp (M k)) (h : ∀ k u, 0 ≤ mean (M k) u)
    (a : ∀ u v, ∑ k, dot u (M k v) = dot u v) : POVM M := by
  have t : ∑ k, M k = 1 := by
    apply LinearMap.ext
    intro v
    apply Apparatus.equal
    intro u
    rw [Monitor.matrix_sum,a,Module.End.one_apply]
  refine ⟨fun k => ⟨s k,h k,fun u => ?_⟩,t⟩
  have b := single_le_sum (s:=univ) (f:=fun j => mean (M j) u) (fun j _ => h j u) (mem_univ k)
  rw [← Monitor.mean_sum,t,mean,Module.End.one_apply,dot_self,Complex.ofReal_re] at b
  exact b

theorem total_matrix (p : POVM M) (u v : X → ℂ) : ∑ k, dot u (M k v) = dot u v := by
  rw [← Monitor.matrix_sum,p.2,Module.End.one_apply]

theorem induced (V : Offset.Map Y X) (a : ∀ u, weight (V u) = weight u) (p : POVM M) :
    POVM (fun k => pullback V (M k)) := by
  have g : ∀ k, Effect (pullback V (M k)) := fun k => pulled_effect _ _ a (p.1 k)
  refine ⟨g,?_⟩
  apply LinearMap.ext
  intro v
  apply Apparatus.equal
  intro u
  rw [Monitor.matrix_sum,Module.End.one_apply]
  simp only [pull_form,total_matrix M p]
  have e := Monitor.subtraction (V v) (V u)
  rw [← map_sub,a,a,a,Monitor.subtraction] at e
  linarith only [e]

variable {H : Operator X} (B : Basis H I)
variable (r : Reference Y) (T : Shift B.energy r Z)
theorem joint_measurement (Q : K → Operator I) (p : POVM Q) :
    POVM (fun k => reading B r T (Q k)) := by
  apply induced (fun k => joined (Q k) 0) _ (deposit_iso B r T)
  refine ⟨fun k => free_effect _ (p.1 k),?_⟩
  apply LinearMap.ext
  intro u
  funext t
  simp only [LinearMap.sum_apply,sum_apply,left_op]
  rw [← sum_apply,← LinearMap.sum_apply,p.2]
  rfl

end ClockNetwork.Reservoir
