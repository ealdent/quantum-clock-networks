import SliceBranchBornEstimate

/-! # One separating event controls the entire finite POVM -/
noncomputable section
namespace ADM.Slice.Branch
open Pair Resolve
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {x y : E} {α β : ℂ} {ε : ℝ} (D : Detector ι E)
  {S : Finset ι}

theorem detector_sub {T : Finset ι} (hst : T ⊆ S)
    (hx : ‖x‖ = 1) (hn : born (D.event S) y ≤ ε) :
    ‖⟪x,D.event T y⟫_ℂ‖ ≤ Real.sqrt ε :=
  off_diagonal (D.event_self T) (D.event_bounds T) hx ((D.event_mono hst y).trans hn)

theorem detector_disjoint {T : Finset ι} (hst : Disjoint S T)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hp : 1-ε ≤ born (D.event S) x) :
    ‖⟪x,D.event T y⟫_ℂ‖ ≤ Real.sqrt ε := by
  apply off_diagonal_left (D.event_self T) (D.event_bounds T) hy
  have he : born (D.event S) x + born (D.event T) x ≤ ‖x‖^2 := D.exclusive hst x
  rw [hx,one_pow] at he
  linarith only [he,hp]

/-- No commutativity of the individual POVM effects is needed. -/
theorem detector_cross (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : 1-ε ≤ born (D.event S) x) (hn : born (D.event S) y ≤ ε) (T : Finset ι) :
    ‖⟪x,D.event T y⟫_ℂ‖ ≤ 2 * Real.sqrt ε := by
  classical
  have hd : Disjoint S (T \ S) := Finset.disjoint_left.mpr fun _ hs ht =>
    (Finset.mem_sdiff.mp ht).2 hs
  have he : D.event T = D.event (T ∩ S) + D.event (T \ S) :=
    (Finset.sum_inter_add_sum_diff T S D.effect).symm
  rw [he,ContinuousLinearMap.add_apply,inner_add_right,two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (detector_sub D Finset.inter_subset_right hx hn)
    (detector_disjoint D hd hx hy hp))

/-- For every event of the same POVM the normalized coherent probability
and the classical mixture differ by at most 2√ε. This is uniform in the
choice of the event, hence bounds total variation on the finite outcome set. -/
theorem detector_mix (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : 1-ε ≤ born (D.event S) x) (hn : born (D.event S) y ≤ ε) (T : Finset ι) :
    |born (D.event T) (normalized (α • x + β • y)) -
      (‖α‖^2 * born (D.event T) x + ‖β‖^2 * born (D.event T) y)| ≤ 2 * Real.sqrt ε := by
  classical
  have he : 1 - D.event T = D.event Tᶜ := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm,Detector.event,Detector.event,Finset.sum_add_sum_compl,D.total]
  refine normalized_interference (D.event_self T) (D.event_bounds T) hx hy hw
    (detector_cross D hx hy hp hn T) ?_
  rw [he]
  exact detector_cross D hx hy hp hn _

#print axioms detector_sub
#print axioms detector_cross
#print axioms detector_mix
end ADM.Slice.Branch
