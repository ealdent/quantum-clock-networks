import Formal.ClockOddTrialContinuity

/-!
The closure of any normalized family of sources is compact. A fixed lower bound for any finite adaptive tree extends to that closure.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddTrial
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open Filter Topology
open scoped Matrix ComplexConjugate
open UnitaryClock (Model)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {A B J : Type} {data : A × Bool → ClockTrials.Table J} {q : B → J × ℝ} {f : A → X → ℂ}
variable {t δ : ℝ}

def limits (f : A → X → ℂ) := closure (Set.range f)

theorem normed (e : Normal f) : Normal (fun i : limits f => i.val) := by
  have c : Continuous (fun x : X → ℂ => dot x x) := by
    unfold dot
    exact continuous_finset_sum _ fun i _ =>
      (continuous_apply i).star.mul (continuous_apply i)
  have a : Set.range f ⊆ {x | dot x x = 1} := by
    rintro _ ⟨i,rfl⟩
    exact e i
  exact fun i => closure_minimal a (isClosed_eq c continuous_const) i.property

theorem bounded (e : Normal f) : IsCompact (limits f) := by
  apply (isCompact_closedBall (0 : X → ℂ) 1).closure_of_subset
  rintro x ⟨j,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
  intro i
  have h := e j
  rw [dot_self,Complex.ofReal_eq_one] at h
  have l : Complex.normSq (f j i) ≤ 1 := by
    conv_rhs => rw [← h]
    exact single_le_sum (f := fun i => Complex.normSq (f j i))
      (fun _ _ => Complex.normSq_nonneg _) (mem_univ _)
  rw [Complex.normSq_eq_norm_sq] at l
  nlinarith

theorem extends_bound {F : ClockTrials.Law Bool Bool} {k : ℕ} (h : ClockTrials.Tree k F)
    (a : ∀ z, δ ≤ F (response C f z) z.2) (z : limits f × Bool) :
    δ ≤ F (response C (fun i : limits f => i.val) z) z.2 := by
  have c := (h.continuous z.2).comp (continuous C z.2)
  have b : Set.range f ⊆ {x | δ ≤ F (response C id (x,z.2)) z.2} := by
    rintro _ ⟨i,rfl⟩
    exact a (i,z.2)
  exact closure_minimal b (isClosed_le continuous_const c) z.1.property

end ClockNetwork.OddTrial
