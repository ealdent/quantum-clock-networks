import Frontiers.path_capacity.extensions.QubitEquality

/-! Put the signals at their actual accumulated path lengths. Zero-cost
links are permitted, so this coordinate need not be injective. -/
namespace PathQubit
open Real SignalRead PathCode Finset
noncomputable section
variable {n : ℕ} (R : Ensemble (n+1) (Fin 2))

def place (i : Fin (n+1)) := ∑ j : Fin n,
  if j.val < i.val then angle R j.castSucc j.succ else 0

theorem first : place R 0 = 0 := by simp [place]

theorem last : place R (Fin.last n) = cost R := by
  simp [place,cost]

theorem step (j : Fin n) :
    place R j.succ = place R j.castSucc + angle R j.castSucc j.succ := by
  have h (k : Fin n) :
      (if k.val < j.succ.val then angle R k.castSucc k.succ else 0) =
      (if k.val < j.castSucc.val then angle R k.castSucc k.succ else 0) +
      (if k = j then angle R k.castSucc k.succ else 0) := by
    by_cases e : k = j
    · subst k
      simp
    · rw [if_neg e,add_zero]
      have w : k.val < j.succ.val ↔ k.val < j.castSucc.val := by
        change k.val < j.val + 1 ↔ k.val < j.val
        omega
      simp only [w]
  simp only [place,h,Finset.sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true]

theorem arrived (i : Fin (n+1)) : place R i ∈ Set.Icc (0:ℝ) (cost R) := by
  constructor
  · apply sum_nonneg
    intro j _
    split
    · exact arccos_nonneg _
    · exact le_rfl
  · apply sum_le_sum
    intro j _
    split
    · exact le_rfl
    · exact arccos_nonneg _

theorem segment (i j : Fin (n+1)) (h : i ≤ j) :
    angle R i j ≤ place R j - place R i := by
  induction j using Fin.induction with
  | zero =>
    have e : i = 0 := le_antisymm h (Fin.zero_le _)
    rw [e,zero_arc,sub_self]
  | succ k ih =>
    rcases h.eq_or_lt with e|e
    · rw [e,zero_arc,sub_self]
    rw [step]
    linarith [ih (Fin.le_castSucc_iff.mpr e),triangle R i k.castSucc k.succ]

theorem commute (i j : Fin (n+1)) : angle R i j = angle R j i := by
  rw [angle,angle,root_symm]

theorem distance (i j : Fin (n+1)) :
    angle R i j ≤ |place R j - place R i| := by
  rcases le_total i j with h|h
  · exact (segment R i j h).trans (le_abs_self _)
  · rw [commute,abs_sub_comm]
    exact (segment R j i h).trans (le_abs_self _)

theorem same_place (i j : Fin (n+1)) (e : place R i = place R j) : R.state i = R.state j := by
  apply (arc_zero_iff R i j).mp
  have h := distance R i j
  rw [e,sub_self,abs_zero] at h
  exact le_antisymm h (arccos_nonneg _)

end
end PathQubit
