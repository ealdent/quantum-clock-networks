import SliceBranchFaithfulBase
import SliceBranchVote

/-! # Strict unsharpness of every nontrivial finite event and of the sign vote -/
noncomputable section
namespace ADM.Slice.Branch.Faithful
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.AntiWick.Infinite (End)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1300000

variable {K : End} {n : ℕ} {v : Sample.Hilbert}

/-- A positive contraction with strictly positive forms at both ends has a
strictly positive defect. Split its expectation into two positive terms. -/
theorem defect_of_forms {A : End} (ha : IsSelfAdjoint A)
    (hl : ∀ x, x ≠ 0 → 0 < Sample.ev x A)
    (hu : ∀ x, x ≠ 0 → 0 < Sample.ev x (1-A)) (hv : v ≠ 0) :
    0 < Sample.ev v (A - A ^ 2) := by
  have h : ⟪A v,A v⟫_ℂ = ⟪v,A (A v)⟫_ℂ := ha.isSymmetric _ _
  have he : Sample.ev v (A - A ^ 2) =
      Sample.ev ((1-A) v) A + Sample.ev (A v) (1-A) := by
    simp only [Sample.ev_eq,sq,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.one_apply,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,← h]
    ring
  rw [he]
  exact add_pos (hl _ (apply_ne (hu v hv))) (hu _ (apply_ne (hl v hv)))

theorem event_defect_pos (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hs : Strict K)
    {S : Finset (Fin (n+1))} (hy : S.Nonempty) (hz : Sᶜ.Nonempty) (hv : v ≠ 0) :
    0 < Sample.ev v (Sample.event K n S - Sample.event K n S ^ 2) := by
  have he : IsSelfAdjoint (Sample.event K n S) := (sampleDetector ha hc n).event_self S
  refine defect_of_forms he (fun _ h => event_pos ha hc hs hy h) ?_ hv
  intro x hx
  rw [← event_compl]
  exact event_pos ha hc hs hz hx

theorem vote_proper (hn : 0 < n) :
    (Vote.nonnegative n).Nonempty ∧ (Vote.nonnegative n)ᶜ.Nonempty := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨⟨Fin.last n,?_⟩,⟨0,?_⟩⟩
  · simp only [Vote.nonnegative,Finset.mem_filter,Finset.mem_univ,true_and,Sample.raw,
      Fin.val_last,sub_nonneg,le_div_iff₀ hp]
    linarith only [hp]
  · simp [Vote.nonnegative,Sample.raw]

theorem defect_pos (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hs : Strict K)
    (hn : 0 < n) (hv : v ≠ 0) :
    0 < Sample.ev v (Vote.effect K n - Vote.effect K n ^ 2) :=
  event_defect_pos ha hc hs (vote_proper hn).1 (vote_proper hn).2 hv

theorem defect_ne (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hs : Strict K)
    (hn : 0 < n) (hv : v ≠ 0) :
    (Vote.effect K n - Vote.effect K n ^ 2) v ≠ 0 :=
  apply_ne (defect_pos ha hc hs hn hv)

#print axioms defect_of_forms
#print axioms event_defect_pos
#print axioms defect_pos
#print axioms defect_ne
end ADM.Slice.Branch.Faithful
