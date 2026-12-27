import Formal.ClockInterveneAffinity

/-! Compare only against alternative input pairs with the same difference of settings. A tie counts as a failure, never as a discarded trial. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
variable {I O L : Type}
variable [Fintype I] [Fintype O]

/-- The scorer knows the requested setting and the observed answers.
The apparatus never receives that setting by any other path. -/
def wins (key : I → L) (model : I → O → ℝ) (i : I) (v : O) : Prop :=
  ∀ j, j ≠ i → key j = key i → model j v < model i v

def hit (key : I → L) (model device : I → O → ℝ) (i : I) :=
  ∑ v, if wins key model i v then device i v else 0

def score (key : I → L) (model device : I → O → ℝ) :=
  (∑ i, hit key model device i) / (Fintype.card I : ℝ)

omit [Fintype I] [Fintype O] in
theorem unique {key : I → L} {model : I → O → ℝ} {i j : I} {v : O}
    (s : wins key model i v) (t : wins key model j v) (e : key i = key j) : i = j := by
  by_contra a
  exact (s j (Ne.symm a) e.symm).asymm (t i a e)

theorem grouped [Fintype L] (key : I → L) (model device : I → O → ℝ)
    (s : ∀ i, Prob (device i))
    (d : ∀ i j, key i = key j → device i = device j) :
    score key model device ≤ (Fintype.card L : ℝ)/Fintype.card I := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← sum_fiberwise univ key]
  calc
    _ ≤ ∑ _ : L, (1:ℝ) := by
      refine sum_le_sum fun k _ => ?_
      by_cases h : ∃ i, key i = k
      · obtain ⟨i,rfl⟩ := h
        unfold hit
        rw [sum_comm,← (s i).total]
        refine sum_le_sum fun v _ => ?_
        by_cases g : ∃ j, key j = key i ∧ wins key model j v
        · obtain ⟨j,w,b⟩ := g
          rw [sum_eq_single_of_mem j (mem_filter.mpr ⟨mem_univ _,w⟩)]
          · rw [if_pos b,d _ _ w]
          intro l a e
          rw [if_neg (fun y => e (unique y b ((mem_filter.mp a).2.trans w.symm)))]
        have m : ∀ j ∈ univ.filter (fun j => key j = key i), ¬ wins key model j v :=
          fun j a y => g ⟨j,(mem_filter.mp a).2,y⟩
        rw [sum_eq_zero (fun j a => if_neg (m j a))]
        exact (s i).pos _
      push Not at h
      simp [h]
    _ = _ := by simp

def sequenceLaw (n : ℕ) (p : I → O → ℝ) (i : I) := copies n (p i)

def rival (key : I → L) (p : I → O → ℝ) (i j : I) :=
  if j ≠ i ∧ key j = key i then affinity (p i) (p j) else 0

theorem one_miss (key : I → L) (p : I → O → ℝ) (s : ∀ i, Prob (p i)) (n : ℕ) (i : I) :
    1 - hit key (sequenceLaw n p) (sequenceLaw n p) i ≤ ∑ j, (rival key p i j)^n := by
  let P := sequenceLaw n p
  let loss (v : Fin n → O) (j : I) :=
    if j ≠ i ∧ key j = key i ∧ P i v ≤ P j v then P i v else 0
  have z : Prob (P i) := valid_copies (s i) n
  rw [← z.total,hit,← sum_sub_distrib]
  calc
    _ ≤ ∑ v, ∑ j, loss v j := by
      refine sum_le_sum fun v _ => ?_
      have k (j : I) (_ : j ∈ univ) : 0 ≤ loss v j := by
        unfold loss
        split
        · exact z.pos _
        exact le_rfl
      split
      · rw [sub_self]
        exact sum_nonneg k
      rename_i h
      unfold wins at h
      push Not at h
      obtain ⟨j,c,e,b⟩ := h
      rw [sub_zero]
      have t := single_le_sum k (mem_univ j)
      rw [show loss v j = P i v from if_pos ⟨c,e,b⟩] at t
      exact t
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      by_cases e : j ≠ i ∧ key j = key i
      · simp only [rival,loss,e.1,e.2,true_and,ne_eq,not_false_eq_true]
        exact confusion (s i) (s j) n
      have k (v : Fin n → O) : loss v j = 0 :=
        if_neg (fun t => e ⟨t.1,t.2.1⟩)
      simp only [k,sum_const_zero,rival,if_neg e]
      exact pow_nonneg le_rfl _
end Decision

end ClockNetwork.Intervene.Visibility
