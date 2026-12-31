import SliceCoupling

/-! # The matching identities are needed only in a spatial neighborhood -/
noncomputable section
namespace ADM.Slice.Coupling
open Module Symbol
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1100000
open Pair Filter Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Q : X → Op E} {A : Op E} {B : Channel → Op E} {x : X}

/-- It suffices to have the matching tests in a neighborhood of the
point under examination. No nearby self-adjointness or continuity of
the field is needed. -/
theorem rigid_local
    (hm : ∀ᶠ y in 𝓝 x, ∀ k, Matches A (B k) (pulse k y) (Q y))
    (hc : ∀ y, Separated x y → Commute (Q x) (Q y))
    (hs : IsSelfAdjoint (Q x))
    (ht : ∀ v : E, ContinuousAt (fun y => Q y v) x) :
    Commute A (Q x) ∧ ∀ k, Commute (B k) (Q x) := by
  classical
  let S := {y | ∀ k, Matches A (B k) (pulse k y) (Q y)}
  let W := S.indicator Q
  have he : W =ᶠ[𝓝 x] Q :=
    hm.mono fun y hy => Set.indicator_of_mem (show y ∈ S from hy) _
  have hx : W x = Q x := he.eq_of_nhds
  have hw (y : X) (k : Channel) : Matches A (B k) (pulse k y) (W y) := by
    by_cases hy : y ∈ S
    · rw [show W y = Q y from Set.indicator_of_mem hy _]
      exact hy k
    rw [show W y = 0 from Set.indicator_of_notMem hy _]
    exact Matches.iff_commute.mpr (Commute.zero_right _)
  rw [← hx]
  refine rigid_at hw ?_ (hx.symm ▸ hs) ?_
  · intro y hy
    rw [hx]
    by_cases h : y ∈ S
    · rw [show W y = Q y from Set.indicator_of_mem h _]
      exact hc y hy
    rw [show W y = 0 from Set.indicator_of_notMem h _]
    exact Commute.zero_right _
  intro v
  exact (ht v).congr (he.symm.mono fun y hy => DFunLike.congr_fun hy v)

#print axioms rigid_local
end ADM.Slice.Coupling
