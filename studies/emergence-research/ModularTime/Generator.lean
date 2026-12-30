import ModularTime.AnalyticTime
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Specialize the unlabelled reconstruction to actual exponentials of
bounded generators. For unitary conjugation on finite matrices, the
real-linear generator is X ↦ -i [H,X]. -/
namespace ModularTime.Time
open Set Filter Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℝ → E} {u v : E} {a b x y : ℝ}

variable [CompleteSpace E] {A B : E →L[ℝ] E}

def reading (A : E →L[ℝ] E) (u : E) (t : ℝ) := NormedSpace.exp ℝ (t • A) u

theorem reading_analytic (A : E →L[ℝ] E) (u : E) : AnalyticOnNhd ℝ (reading A u) univ := by
  let h := (1 : ℝ →L[ℝ] ℝ).smulRight A
  let k := ContinuousLinearMap.apply ℝ E u
  intro t _
  exact (k.analyticAt _).comp ((NormedSpace.exp_analytic _).comp (h.analyticAt t))

theorem reading_law (A : E →L[ℝ] E) (u : E) (t : ℝ) :
    HasDerivAt (reading A u) (A (reading A u t)) t :=
  (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' A t)

theorem reading_run (reg : A u ≠ 0)
    (keep : ∀ t, ‖reading A (A u) t‖ = ‖A u‖) :
    Run (reading A u) A ‖A u‖ where
  positive := norm_pos_iff.mpr reg
  moves := reading_law A u
  speed t := by
    have k : HasDerivAt (reading A u) (reading A (A u) t) t :=
      (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_const A t)
    rw [(reading_law A u t).unique k,keep]

theorem automatic (p : Run f A a) : AnalyticOnNhd ℝ f univ := by
  have same : f = reading A (f 0) := by
    refine ODE_solution_unique_univ (v := fun _ z => A z) (s := fun _ => univ)
      (t₀ := 0) (fun _ => A.lipschitz.lipschitzOnWith)
      (fun t => ⟨p.moves t,mem_univ _⟩) (fun t => ⟨reading_law _ _ t,mem_univ _⟩) ?_
    simp [reading, NormedSpace.exp_zero]
  rw [same]
  exact reading_analytic _ _

theorem reconstruct (ra : A u ≠ 0) (rb : B v ≠ 0)
    (ka : ∀ t, ‖reading A (A u) t‖ = ‖A u‖)
    (kb : ∀ t, ‖reading B (B v) t‖ = ‖B v‖)
    (common : ¬ (range (reading A u) ∩ range (reading B v)).Countable) :
    ∃ c, (c = ‖A u‖/‖B v‖ ∨ c = -(‖A u‖/‖B v‖)) ∧
      (∀ x ∈ Submodule.span ℝ (range (reading A u)), A x = c • B x) ∧
      ∀ x y, reading A u x = reading B v y →
        ∀ t, reading A u t = reading B v (y + c*(t-x)) :=
  uncountable (reading_run ra ka) (reading_run rb kb) (reading_analytic _ _) common

end
end ModularTime.Time
