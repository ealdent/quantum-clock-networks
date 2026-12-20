import Formal.ClockStationaryEquation

/-!
Each requested time corresponds to an invariant joint test.
No independent reference is appended to an unknown input. Changing
the test setting is distinct from the passage of external time.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {K F M : Operator X} {E : I → ℝ} (B : Bands K E)

variable {W : Z → ℝ} (D : Bands F W) (a b τ : ℝ) (f : SymmetricOp F) (c : Commute F K)
variable (s : SymmetricOp K) (m : Effect M) (p : Commute F M)
include f c

theorem free_flow (u : X → ℂ) :
    flow B a b τ (F u) = F (flow B a b τ u) := by
  simp only [flow,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact sum_congr rfl fun i _ => by rw [commute_apply _ _ (B.commute F f c i)]

include s m p
theorem setting :
    ∃ T, Effect T ∧ Commute (joint F K E a) T ∧
      ∀ u, mean T (mark B u) = mean M (flow B a b τ u) := by
  have h := pulled_effect _ _ (constant_weight B a b s τ) m
  have r := pulled_commutes _ _ _ _ f f (free_flow B a b τ f c) p
  obtain ⟨T,g,w,q⟩ := (test_iff B a f s c h).mpr r
  exact ⟨T,g,w,fun u => by rw [q,mean,pull_form];rfl⟩

theorem stationary_setting :
    ∃ T, Effect T ∧ Commute (joint F K E a) T ∧
      ∀ u, prediction B D T u = mean M (flow B a b τ u) := by
  have h := pulled_effect _ _ (constant_weight B a b s τ) m
  have r := pulled_commutes _ _ _ _ f f (free_flow B a b τ f c) p
  obtain ⟨T,g,w,q⟩ := (recover B D a f s c h).mpr r
  exact ⟨T,g,w,fun u => by rw [q,mean,pull_form];rfl⟩

end ClockNetwork.Stationary
