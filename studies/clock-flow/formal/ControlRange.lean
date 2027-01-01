import ClockFlow.ControlFinite
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.IntermediateValue

/-! The attainable values of any continuous real response cover
the interval between any two results. A countable menu of outputs in a
metric space can assign only one value to the whole group. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V Q : Operator I} {K X : Type*} {D : K → Operator I}

def bridge (U V : Operator I) (t : ℝ) := U * setting (Uᴴ*V) t

theorem bridges (a : allowed D U) (b : allowed D V) :
    Continuous (bridge U V) ∧ bridge U V 0 = U ∧ bridge U V 1 = V ∧
      ∀ t, allowed D (bridge U V t) := by
  have k := a.adj.mul b
  refine ⟨continuous_const.mul (setting_continuous k.1),?_,?_,fun t => a.mul (k.arc t)⟩
  · rw [bridge,setting_start k.1,Matrix.mul_one]
  rw [bridge,setting_end k.1,← Matrix.mul_assoc,
    show U*Uᴴ=1 from (unitary.mem_iff.mp a.1).2,Matrix.one_mul]

theorem response (a : allowed D U) (b : allowed D V)
    {r : Operator I → ℝ} (h : Continuous r) {y : ℝ} (l : r U ≤ y) (t : y ≤ r V) :
    ∃ W, allowed D W ∧ r W=y := by
  obtain ⟨k,p,q,s⟩ := bridges a b
  obtain ⟨x,w⟩ := intermediate_value_univ (0:ℝ) 1 (h.comp k)
    (show y ∈ Set.Icc _ _ from ⟨by simpa only [Function.comp_apply,p],by simpa only [Function.comp_apply,q]⟩)
  exact ⟨_,s x,w⟩

theorem countable_values [MetricSpace X] (a : allowed D U) (b : allowed D V)
    {f : Operator I → X} (h : Continuous f) {S : Set X} (p : S.Countable)
    (q : ∀ W, allowed D W → f W ∈ S) : f U=f V := by
  let d (x : X) := dist x (f U)
  have c : Continuous (d ∘ f) := h.dist continuous_const
  have k : Set.Icc (d (f U)) (d (f V)) ⊆ d '' S := by
    intro y hy
    obtain ⟨W,m,w⟩ := response a b c hy.1 hy.2
    exact ⟨_,q _ m,w⟩
  have e := Cardinal.Real.Icc_countable_iff.mp ((p.image d).mono k)
  simp [d] at e
  exact e.symm

end ClockFlow.Conserving
