import ClockFlow.SnapshotBound

/-! Sum the forced agreements and attain the bound. No assumption
of a time distribution or the duration between labels enters. -/
noncomputable section
namespace ClockFlow.Snapshot
open Finset
variable {I E B : Type*} [Fintype I] {p : I → ℝ} {d : I → E} {b : I → B}
  {w v : I → I → ℝ} {i j k l : I}
variable {A C S : Finset I}
variable [DecidableEq E] [DecidableEq B] {e : E} {r : B}
variable [Fintype E] [Fintype B]

def least (d : I → E) (b : I → B) (p : I → ℝ) := ∑ e, ∑ r, forced d b p e r

omit [Fintype E] [Fintype B] in
theorem Law.mark_row (a : Law d p w) (h : i ∈ part d b e r) :
    ∑ j, w i j*equalMark b i j=∑ j ∈ part d b e r, w i j := by
  simp only [part,sector,mem_filter,mem_univ,true_and] at h
  rw [part,sum_filter,sector,sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases z : d j=e
  · simp [z,equalMark,h.2,eq_comm]
  have q : d i≠d j := fun y => z (y.symm.trans h.1)
  simp [a.keep _ _ q]

theorem Law.marks (a : Law d p w) (b : I → B) :
    mean w (equalMark b)=∑ e, ∑ r, box w (part d b e r) (part d b e r) := by
  rw [mean,← sum_fiberwise univ d]
  apply sum_congr rfl
  intro e _
  rw [← sum_fiberwise _ b]
  apply sum_congr rfl
  intro r _
  exact sum_congr rfl fun i h => a.mark_row (b:=b) (e:=e) (r:=r) h

theorem Law.bounds (a : Law d p w) (b : I → B) :
    mean w (equalMark b) ∈ Set.Icc (least d b p) (∑ i, p i) := by
  constructor
  · rw [a.marks]
    exact sum_le_sum fun e _ => sum_le_sum fun r _ => a.floor b e r
  apply sum_le_sum
  intro i _
  rw [← a.row]
  apply sum_le_sum
  intro j _
  exact mul_le_of_le_one_right (a.pos _ _) (by unfold equalMark; split <;> norm_num)

theorem minimum_agreement (d : I → E) (b : I → B) (h : ∀ i, 0≤p i) :
    ∃ w, Law d p w ∧ unordered w ∧ mean w (equalMark b)=least d b p := by
  obtain ⟨w,a,l,t⟩ := attain_all d b h
  exact ⟨_,a,l,by rw [a.marks]; simp only [t,least]⟩

end ClockFlow.Snapshot
