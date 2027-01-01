import SplitSemiTest

/-! # Finitely many commutator programs at any fixed word and depth cutoff -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM (Slot)
variable {n : ℕ}

theorem short_words (α : Type) [Finite α] (k : ℕ) :
    {l : List α | l.length ≤ k}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton ([] : List α)).subset fun l h => ?_
    simpa using h
  | succ k ih =>
    have h := Set.Finite.image2 (@List.cons α) Set.finite_univ ih
    refine ((Set.finite_singleton ([] : List α)).union h).subset ?_
    rintro (_ | ⟨a,l⟩) hl
    · exact Or.inl rfl
    · exact Or.inr ⟨a,Set.mem_univ _,l,Nat.le_of_succ_le_succ hl,rfl⟩

theorem Test.level_finite (n k : ℕ) : {t : Test n | t.level ≤ k}.Finite := by
  induction k with
  | zero =>
    refine ((short_words (Addr n Slot) 0).image Test.word).subset ?_
    rintro (l|⟨u,v⟩|⟨u,v⟩) h
    · exact ⟨l,h,rfl⟩
    · exact False.elim (Nat.not_succ_le_zero _ h)
    · exact False.elim (Nat.not_succ_le_zero _ h)
  | succ k ih =>
    have p := Set.Finite.image2 Test.pair ih ih
    have m := Set.Finite.image2 Test.mul ih ih
    refine (((short_words (Addr n Slot) (k+1)).image Test.word).union (p.union m)).subset ?_

    rintro (l|⟨u,v⟩|⟨u,v⟩) h
    · exact Or.inl ⟨l,h,rfl⟩
    · have b := max_le_iff.mp (Nat.le_of_succ_le_succ (show max u.level v.level + 1 ≤ k+1 from h))
      exact Or.inr (Or.inl ⟨u,b.1,v,b.2,rfl⟩)
    · have b := max_le_iff.mp (Nat.le_of_succ_le_succ (show max u.level v.level + 1 ≤ k+1 from h))
      exact Or.inr (Or.inr ⟨u,b.1,v,b.2,rfl⟩)

#print axioms short_words
#print axioms Test.level_finite

end ADM.Split.Semi
