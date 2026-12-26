import ClockFlow.MixErase

/-! Common support of a single reachable column is enough to
isolate just those two rows. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

def together (C : Kit I) (i j : I) := ∃ v, column C v ∧ v i ≠ 0 ∧ v j ≠ 0
def thin (v : I → ℂ) (i j : I) := ∀ k, k≠i → k≠j → v k=0

theorem thin_clear (h : together C i j) (n : i≠j) (D : Finset I) (x : i∉D) (y : j∉D) :
    ∃ v, column C v ∧ v i≠0 ∧ v j≠0 ∧ ∀ l ∈ D, v l=0 := by
  induction D using Finset.induction_on with
  | empty =>
    obtain ⟨v,a,b,c⟩ := h
    exact ⟨v,a,b,c,by simp⟩
  | @insert k D _ ih =>
    obtain ⟨p,r⟩ : i≠k ∧ i∉D := by simpa using x
    obtain ⟨q,s⟩ : j≠k ∧ j∉D := by simpa using y
    obtain ⟨v,c,a,b,z⟩ := ih r s
    obtain ⟨w,u,e,f,g,l⟩ := erase c n a b p q
    refine ⟨_,u,e,f,fun m d => ?_⟩
    rcases mem_insert.mp d with t|t
    · rwa [t]
    exact l _ (z m t)

theorem thin_pair (h : together C i j) (n : i≠j) :
    ∃ v, column C v ∧ v i≠0 ∧ v j≠0 ∧ thin v i j := by
  obtain ⟨v,a,b,c,g⟩ := thin_clear h n (univ.filter (fun k => k≠i ∧ k≠j))
    (by simp) (by simp)
  exact ⟨_,a,b,c,fun l x y => g _ (by simp [x,y])⟩

theorem thin_sum (h : column C v) (n : i≠j) (a : thin v i j) :
    mass v i + mass v j = 1 := by
  rw [← h.total]
  have t : ∑ k ∈ ({i,j} : Finset I), Complex.normSq (v k) = ∑ k, Complex.normSq (v k) := by
    apply sum_subset (subset_univ _)
    intro l _ k
    obtain ⟨x,y⟩ : l≠i ∧ l≠j := by simpa using k
    rw [a l x y,Complex.normSq_zero]
  rw [← t,sum_pair n]
  rfl

omit [Fintype I] in
theorem shift_fixed (v : I → ℂ) (z : ℂ) {l : I} (a : v l=0) : Fixed (shift v z) l := by
  intro k
  simp [shift_entry,a]

end ClockFlow.Mixing
