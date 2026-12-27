import Formal.ClockInterveneGrid

/-! When each diagonal of a square grid can contribute at most k passes, the exact total budget is the number of points in the first k rows or columns. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
variable {m k : ℕ}

def rank (q : Question m) := min q.1.val q.2.val

def offsetSet (d : Fin (m+m-1)) := univ.filter (fun q : Question m => difference q = d)

def capacity (m k : ℕ) : ℝ :=
  ((m:ℝ)*m - ((m-k:ℕ):ℝ)*((m-k:ℕ):ℝ))/((m:ℝ)*m)

theorem shrink (m k : ℕ) :
    (univ.filter (fun q : Question m => k ≤ rank q)).card = (m-k)*(m-k) := by
  let f (q : Question (m-k)) : Question m :=
    (⟨q.1.val+k,by omega⟩,⟨q.2.val+k,by omega⟩)
  rw [← show (univ : Finset (Question (m-k))).card = (m-k)*(m-k) by simp [Question]]
  symm
  apply card_bij (fun q _ => f q)
  · intro q _
    simp [f,rank]
  · intro a _ b _ h
    have u := congrArg (fun x : Question m => x.1.val) h
    have v := congrArg (fun x : Question m => x.2.val) h
    simp only [f,add_left_inj] at u v
    exact Prod.ext (Fin.ext u) (Fin.ext v)
  intro b t
  have e := (mem_filter.mp t).2
  unfold rank at e
  exact ⟨(⟨b.1.val-k,by omega⟩,⟨b.2.val-k,by omega⟩),mem_univ _,
    Prod.ext (Fin.ext (by dsimp [f]; omega)) (Fin.ext (by dsimp [f]; omega))⟩

def leading (k : ℕ) (q : Question m) : ℝ := if rank q < k then 1 else 0

theorem counted (m k : ℕ) :
    ∑ q : Question m, leading k q =
    (m:ℝ)*m - ((m-k:ℕ):ℝ)*((m-k:ℕ):ℝ) := by
  have e (q : Question m) : leading k q = 1 - (if k ≤ rank q then 1 else 0) := by
    unfold leading
    split_ifs <;> first | omega | norm_num
  simp only [e,sum_sub_distrib,sum_boole,shrink]
  simp [Question]

theorem at_least {d : Fin (m+m-1)} {q : Question m} (a : difference q = d)
    (b : k ≤ rank q) :
    (k:ℝ) ≤ ∑ j ∈ offsetSet d, leading k j := by
  let f (t : Fin k) : Question m :=
    (⟨q.1.val-rank q+t.val,by unfold rank at *; omega⟩,
      ⟨q.2.val-rank q+t.val,by unfold rank at *; omega⟩)
  unfold leading
  rw [sum_boole]
  norm_cast
  refine le_trans (show k ≤ (univ : Finset (Fin k)).card by simp) ?_
  apply card_le_card_of_injOn f
  · intro x _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [← a,same_difference]
      dsimp [f,rank]
      omega
    dsimp [f,rank]
    omega
  intro x _ y _ e
  have z := congrArg (fun i : Question m => i.1.val) e
  exact Fin.ext (by dsimp [f] at z; omega)

theorem allocated (f : Question m → ℝ) (h : ∀ q, f q ≤ 1)
    (b : ∀ d : Fin (m+m-1), (∑ q ∈ offsetSet d, f q) ≤ k) :
    (∑ q, f q)/(Fintype.card (Question m) : ℝ) ≤ capacity m k := by
  simp only [capacity,← counted,Question,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← sum_fiberwise univ difference,← sum_fiberwise univ difference (leading k)]
  apply sum_le_sum
  intro d _
  by_cases e : ∃ q : Question m, difference q = d ∧ k ≤ rank q
  · obtain ⟨q,a,y⟩ := e
    exact (b d).trans (at_least a y)
  refine sum_le_sum fun q r => ?_
  rw [leading,if_pos (lt_of_not_ge (fun t => e ⟨q,(mem_filter.mp r).2,t⟩))]
  exact h _
end Decision

end ClockNetwork.Intervene.Visibility
