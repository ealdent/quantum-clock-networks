import Formal.ClockReroot

/-!
A lower bound complements the upper bound. With at least two
occupied clocks the expected number of disputed edges is at least
one quarter. This is an ambiguity count, not a decoding error rate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Circle Hands

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable (z : Pattern (graph n))

theorem has_child (a : 2 ≤ lengthOf z) : ∃ j, sees z.val.2 j z.val.1 := by
  let s := (active z.val.2).erase z.val.1
  have h : s.Nonempty := by
    unfold lengthOf at a
    rw [← card_pos]; unfold s
    by_cases v : z.val.1 ∈ active z.val.2
    · rw [card_erase_of_mem v]; omega
    rw [erase_eq_of_notMem v]; omega
  obtain ⟨r,e⟩ := (z.property.built (track n)).ranked
  obtain ⟨j,b,m⟩ := exists_min_image s r h
  obtain ⟨k,a,_⟩ := z.property.parent (mem_erase.mp b).1 (mem_active.mp (mem_erase.mp b).2)
  by_cases t : k = z.val.1
  · exact ⟨j,t ▸ a⟩
  exact ((m _ (mem_erase.mpr ⟨t,mem_active.mpr (z.property.honest.cites a)⟩)).not_gt (e _ _ a)).elim

theorem loses {j : ZMod n} (h : sees z.val.2 j z.val.1) (p : ZMod n → Bool)
    (u : p z.val.1 = false) (b : p j = false) : 1 ≤ disputed z p := by
  let x := history (track n) z p
  have v := legal (track n) z p
  have s := ((shape (track n) z p).2 _ _).mpr h
  have e : candidate p (sent x) j z.val.1 :=
    ⟨j,shift x z.val.1 j,alternative v s u b,identical v s u b,(sees_root s _).mpr rfl⟩
  obtain ⟨d,k⟩ : ∃ d, prev d j = z.val.1 := by
    rcases sees_adj h with r|r
    · exact ⟨true,r.symm⟩
    exact ⟨false,r.symm⟩
  have nn (d i) (_ : i ∈ univ) : (0:ℝ) ≤ if uncertain z d i p then 1 else 0 :=
    by split <;> norm_num
  have g : uncertain z d j p := by unfold uncertain; rw [k]; exact ⟨h,e⟩
  exact (if_pos g).symm.le.trans ((single_le_sum (nn d) (mem_univ j)).trans
    (single_le_sum (fun r _ => sum_nonneg (nn r)) (mem_univ d)))

theorem disputed_nn (p : ZMod n → Bool) : 0 ≤ disputed z p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem irreducible (h : 2 ≤ lengthOf z) : 1/4 ≤ ∑ p, μ p * disputed z p := by
  obtain ⟨j,k⟩ := has_child z h
  have d := (sees_adj k).ne
  have t := constant_risk {j,z.val.1} false
  rw [risk,card_pair d,show (1/2:ℝ)^2 = 1/4 by norm_num] at t
  rw [← t]
  apply sum_le_sum
  intro p _
  have m : 0 ≤ μ p := Complex.normSq_nonneg _
  split
  next e =>
    exact le_mul_of_one_le_right m (loses z k p (e _ (by simp)) (e _ (by simp)))
  exact mul_nonneg m (disputed_nn ..)

end ClockNetwork.Records
