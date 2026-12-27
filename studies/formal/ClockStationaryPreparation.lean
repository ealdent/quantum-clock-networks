import Formal.ClockStationaryLocal

/-!
Resolve the free energy and forget its outcome. The resulting mixture
is stationary for the full system and marker. It preserves every
probability specified by an effect commuting with the free law.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {K F M : Operator X} {E : I → ℝ} (B : Bands K E)

variable {W : Z → ℝ} (D : Bands F W)
def prepare (u : X → ℂ) (j : Z) := mark B (D.part j u)
def prediction (T : Operator (X × I)) (u : X → ℂ) := ∑ j, mean T (prepare B D u j)

theorem normalized (u : X → ℂ) :
    ∑ j, weight (prepare B D u j) = weight u := by
  simp only [prepare,isometry,Grouped.mass]

variable (a : ℝ) (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K)
include f c
theorem settled (u : X → ℂ) (j : Z) : Eigen (joint F K E a) (W j) (prepare B D u j) :=
  stationary B a f c (D.value j u)

include s
theorem recover (m : Effect M) :
    (∃ T, Effect T ∧ Commute (joint F K E a) T ∧
      ∀ u, prediction B D T u = mean M u) ↔ Commute F M := by
  constructor
  · rintro ⟨T,p,_,e⟩
    have q : pinch D (pullback (mark B) T) = M := by
      apply by_mean (effect D _ (pulled_effect _ _ (isometry B) p)).herm m.herm
      intro u
      rw [pinched,← e,prediction]
      exact sum_congr rfl fun i _ => by rw [mean,pull_form];rfl
    rw [← q]
    exact conserved D _ f
  intro t
  obtain ⟨T,p,q,g⟩ := (test_iff B a f s c m).mpr t
  refine ⟨T,p,q,fun u => ?_⟩
  simp only [prediction,prepare,g,← pinched,fixed D m.herm t]

end ClockNetwork.Stationary
