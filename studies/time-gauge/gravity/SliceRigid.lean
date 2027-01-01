import SliceFloor
import SliceNumerical

/-! # A moving bounded observable and an omitted energy enforce short-time back-action -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace GroupLaw
open MeasureTheory Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {W R Y : Op E} {c δ r t a b : ℝ} {x y : E}


/-- Energy bounded on either side is enough. Attains refers to a unit-vector
expectation on the exact generator domain, not the eigenvalue equation. -/
theorem commutes_of_miss (hu : GroupLaw U) (hy : IsSelfAdjoint Y)
    {e : ℝ} (hm : ¬ Attains U r e) (hq : Quiet U Y Y) (t : ℝ) : Commute Y (U t) := by
  rcases hu.omit_dichotomy hm with hl | hl
  · exact hu.quiet_commutes (hu.lower_iff.mpr hl) hy hq t
  have hr : Lower (fun s => U (-s)) (-e) := by
    refine hu.reversed.lower_iff.mpr fun a ha => ?_
    have h : Attains U 0 (-a) := by simpa using attain_reverse ha
    exact neg_le.mp (by simpa using hl _ h)
  simpa using hu.reversed.quiet_commutes hr hy (hu.quiet_reverse hy hq) (-t)

/-- Exact, qualitative lower bound. The conclusion is frequent near zero,
not a liminf estimate or a statement about differentiability. -/
theorem frequent_of_miss (hu : GroupLaw U) (hy : IsSelfAdjoint Y)
    {e : ℝ} (hm : ¬ Attains U r e) (hn : ¬ Commute Y (U t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ s in 𝓝[>] (0:ℝ),
      ε * s ≤ ‖Y * (U (-s) * Y * U s) - U (-s) * Y * U s * Y‖ := by
  by_contra! h
  refine hn (hu.commutes_of_miss hy hm ?_ t)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ha := not_frequently.mp (h ε hε)
  filter_upwards [ha,self_mem_nhdsWithin] with s hs ht
  replace hs := lt_of_not_ge hs
  have ht' : 0 < s := ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (norm_nonneg _) ht'.le)]
  exact (div_lt_iff₀ ht').mpr hs
#print axioms commutes_of_miss
#print axioms frequent_of_miss

end GroupLaw

end ADM.Slice
