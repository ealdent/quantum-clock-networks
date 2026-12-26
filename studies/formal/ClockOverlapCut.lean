import Formal.ClockOverlapEvidence

/-! A cut splits just one report into its yes and no contacts.
Every cut bounds the possible excess yes weight. Equality holds
when all the outward entries have reached their upper bounds. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

def tag (o : V) (yes S : V → Prop) (i j : V) : Prop :=
  if i = o then yes j else S i

def crosses (o : V) (yes S : V → Prop) (i j : V) : Prop :=
  tag o yes S i j ∧ ¬tag o yes S j i

def cost (o : V) (yes S : V → Prop) (c : Table V) :=
  ∑ i, ∑ j, if crosses o yes S i j then c i j else 0

variable {J c : Table V}

theorem cancel (p : V → V → Prop) (s : ∀ i j, p i j → p j i) (f : Skew J) :
    (∑ i, ∑ j, if p i j then J i j else 0) = 0 := by
  have z : (∑ i, ∑ j, if p i j then J i j else 0) =
      -(∑ i, ∑ j, if p i j then J i j else 0) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [show p i j ↔ p j i from ⟨s i j,s j i⟩]
    split
    · exact f i j
    · simp
  linarith

theorem balance (f : Free c J) (o : V) (yes S : V → Prop) :
    score o yes J = cost o yes S J := by
  let t := tag o yes S
  have a : score o yes J = ∑ i, ∑ j, if t i j then J i j else 0 := by
    rw [sum_eq_single o]
    · simp [score,t,tag]
    · intro i _ u
      simp only [t,tag,if_neg u]
      by_cases b : S i
      · simp only [if_pos b]
        exact f.zero i
      · simp [b]
    · simp
  have b := cancel (fun i j => t i j ∧ t j i) (fun _ _ h => h.symm) f.skew
  rw [a]
  refine Eq.trans ?_ ((congrArg (cost o yes S J + ·) b).trans (add_zero _))
  rw [cost,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold crosses
  by_cases x : tag o yes S i j <;> by_cases y : tag o yes S j i <;> simp [t,x,y]

theorem bound (f : Free c J) (o : V) (yes S : V → Prop) :
    score o yes J ≤ cost o yes S c := by
  rw [balance f o yes S,cost,cost]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by split; exact f.le i j; exact le_rfl

theorem exact_cut (f : Free c J) (o : V) (yes S : V → Prop)
    (s : ∀ i j, crosses o yes S i j → J i j = c i j) :
    score o yes J = cost o yes S c := by
  rw [balance f o yes S,cost,cost]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split
  · exact s i j ‹_›
  · rfl

end ClockNetwork.Overlap.Network
