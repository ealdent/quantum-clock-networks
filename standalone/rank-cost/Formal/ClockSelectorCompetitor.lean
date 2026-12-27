import Formal.ClockSelectorVacancy

/-!
Every occupied cell before the empty suffix carries the
excitation on B. A vacancy on the right disables the exchange
at the last excited cell. The rest of the block has no
permitted exchange either.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (k : Cut m) (i : Fin m)

theorem no_fault (j : Fin m) : (forbid (cell P) i j).act (trial P k) = 0 := by
  rw [forbid]
  split
  · simp [Test.first_act,trial_bit]
  rfl

theorem guard_on_trial (p : Fin m → Prop) (x : Bool) :
    (guardAt (cell P) p x).act (trial P k) = 0 ∨
    (guardAt (cell P) p x).act (trial P k) = trial P k := by
  rw [guardAt]
  split
  · rw [trial_bit]; split <;> simp
  exact .inr rfl

theorem no_slide (e : k.val < m) : (move (cell P) i).act (trial P k) = 0 := by
  rw [move,Test.first_act,controls,Test.first_act]
  rcases guard_on_trial P k (fun j => FollowsBit j i) true with h|h
  · rw [h,map_zero,map_zero]
  rw [h]
  by_cases p : i.val < k.val
  · have g : ∃ j, FollowsBit i j := ⟨⟨i.val+1,by omega⟩,rfl⟩
    rw [guardAt,dif_pos g,trial_bit,if_neg (by simp),map_zero]
  rcases guard_on_trial P k (FollowsBit i) false with q|q
  · rw [q,map_zero]
  rw [q]
  apply silent (filled P k) (difference (cell P))
  rw [filled,if_neg p,empty_switch]

theorem count_vacant :
    (∑ j : Fin m, if j.val < k.val then (0:ℝ) else 1) = (m:ℝ)-k.val := by
  have e : k.val ≤ m := by omega
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k.val then (0:ℝ) else 1),
    ← sum_range_add_sum_Ico _ e]
  have a : ∑ j ∈ range k.val, (if j < k.val then (0:ℝ) else 1) = 0 :=
    sum_eq_zero fun _ h => if_pos (mem_range.mp h)
  have b : ∑ j ∈ Ico k.val m, (if j < k.val then (0:ℝ) else 1) = ∑ _ ∈ Ico k.val m, (1:ℝ) :=
    sum_congr rfl fun _ h => if_neg (not_lt.mpr (mem_Ico.mp h).1)
  simp [a,b,Nat.cast_sub e]

theorem vacancy_cost (e : k.val < m) :
    loss (cell P) (trial P k) = (m:ℝ)-k.val := by
  have a (i j : Fin m) : (forbid (cell P) i j).cost (trial P k) = 0 :=
    (Test.zero ..).mpr (no_fault P k i j)
  have b (i : Fin m) : (move (cell P) i).cost (trial P k) = 0 :=
    (Test.zero ..).mpr (no_slide P k i e)
  simp only [loss,a,b,trial_leak,sum_const_zero,mul_zero,add_zero,count_vacant]

theorem free_trial :
    Eigen (copies (independentOp G) (Fin m))
      ((m:ℝ)*(2+δ) - δ*(m-k.val)) (trial P k) := by
  let r (i : Fin m) := (2+δ) - δ * (if i.val < k.val then (0:ℝ) else 1)
  have h : ∑ i, r i = (m:ℝ)*(2+δ) - δ*(m-k.val) := by
    simp only [r,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum,count_vacant]
  rw [← h]
  refine tensor_eigen _ _ _ fun j => ?_
  by_cases w : j.val < k.val
  · simpa [filled,r,w] using cell_energy P true
  simpa [filled,r,w] using empty_energy P

end ClockNetwork.Selection
