import Formal.ClockInterveneSides
import Formal.ClockInterveneHandOff

/-! Read the two statistics using only the observers' separate
questions. No postselection. The sign on the imaginary-axis query
cancels terms where the two changes go in opposite directions. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

open scoped Classical
variable {I : Type}
def horizontal {i j : I} (d : i ≠ j) : Query I := ⟨i,j,d,1,by simp⟩
def vertical {i j : I} (d : i ≠ j) : Query I := ⟨i,j,d,Complex.I,by simp⟩

def vote (q : Query I) (x y : Four I) :=
  answers q q false false x y + answers q q true true x y -
    answers q q false true x y - answers q q true false x y

theorem vote_entry (q : Query I) (x y : Four I) :
    vote q x y = localPair (spin q.z (twin q.i) (twin q.j))
      (spin q.z (twin q.i) (twin q.j)) x y := by
  simp only [vote,answers,localPair,ask,button,sgn,if_true,Bool.false_eq_true,if_false]
  ring

theorem vote_diff {i j : I} (d : i ≠ j) (x y : Four I) :
    vote (horizontal d) x y - vote (vertical d) x y =
      2 * (blade (screen i) (screen j) x y + blade (screen j) (screen i) x y) := by
  have a (k l : I) : blade (screen k) (screen l) =
      localPair (blade (twin k) (twin l)) (blade (twin k) (twin l)) :=
    (pair_blade (twin k) (twin l) (twin k) (twin l)).symm
  rw [vote_entry,vote_entry,a,a]
  simp only [horizontal,vertical,localPair,spin,map_one,conj_I]
  linear_combination
    -(blade (twin i) (twin j) (west x) (west y) - blade (twin j) (twin i) (west x) (west y)) *
    (blade (twin i) (twin j) (east x) (east y) - blade (twin j) (twin i) (east x) (east y)) *
      Complex.I_sq

variable [Fintype I]
def contrast (ρ : Table (Four I)) (q : Query I) :=
  weight ρ (answers q q false false) + weight ρ (answers q q true true) -
    weight ρ (answers q q false true) - weight ρ (answers q q true false)

theorem contrast_vote (ρ : Table (Four I)) (q : Query I) :
    contrast ρ q = weight ρ (vote q) := by
  simp only [contrast,vote,weight,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]

theorem read_off (ρ : Table (Four I)) {i j : I} (d : i ≠ j) :
    contrast ρ (horizontal d) - contrast ρ (vertical d) =
      2 * (ρ (screen j) (screen i) + ρ (screen i) (screen j)) := by
  rw [contrast_vote,contrast_vote,← read_entry ρ (screen i) (screen j),
    ← read_entry ρ (screen j) (screen i)]
  simp only [weight,← sum_sub_distrib,← mul_sub,vote_diff,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def recovered (ρ : Table (Four I)) (i j : I) :=
  if d : i = j then
    (weight ρ (localPair (blade (twin i) (twin i)) (blade (twin i) (twin i)))).re
  else (contrast ρ (horizontal d) - contrast ρ (vertical d)).re/4

theorem coefficient {ρ : Table (Four I)} (s : State ρ) (i j : I) :
    recovered ρ i j = (ρ (screen i) (screen j)).re := by
  unfold recovered
  split
  · subst j
    rw [pair_blade,read_entry]
    rfl
  rename_i d
  rw [read_off ρ d,entry_symm s.gram (screen j) (screen i)]
  simp
  ring

theorem reconstructed {ρ : Table (Four I)} (s : State ρ) :
    ∑ i, ∑ j, recovered ρ i j = bright screen ρ := by simp only [coefficient s,bright]

end ClockNetwork.Intervene.Carrier
