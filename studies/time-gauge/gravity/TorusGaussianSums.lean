import TorusGaussianDensity

/-! # Reindexing the first two factorial moments of an occupation row -/
noncomputable section
namespace ADM.Quantum.Osgood

abbrev Row (κ : Type) := Multiset κ × Multiset κ

variable {κ : Type}

def bump (i : κ) (r : Row κ) : Row κ := (i ::ₘ r.1,r.2)

private theorem bump_injective (i : κ) : Function.Injective (bump i) := by
  intro x y h
  have e := congrArg Prod.snd h
  exact Prod.ext ((Multiset.cons_inj_right i).mp (congrArg Prod.fst h)) e

variable [DecidableEq κ]

def countOn (S : Finset κ) (r : Row κ) : ℕ := ∑ i ∈ S, r.1.count i

theorem count_bump {S : Finset κ} {i : κ} (hi : i ∈ S) (r : Row κ) :
    countOn S (bump i r) = countOn S r + 1 := by
  simp [countOn,bump,Multiset.count_cons,Finset.sum_add_distrib,hi]

theorem count_first (S : Finset κ) (f : Row κ → ℂ) (b : κ → ℂ)
    (h : ∀ i ∈ S, HasSum (fun r => ((r.1.count i : ℂ)+1) * f (bump i r)) (b i)) :
    HasSum (fun r => (countOn S r : ℂ)*f r) (∑ i ∈ S, b i) := by
  have hi (i) (his : i ∈ S) : HasSum (fun r : Row κ => (r.1.count i : ℂ)*f r) (b i) := by
    have hz (r : Row κ) (hr : r ∉ Set.range (bump i)) : (r.1.count i : ℂ)*f r = 0 := by
      have hn : i ∉ r.1 := fun hm =>
        hr ⟨(r.1.erase i,r.2),Prod.ext (Multiset.cons_erase hm) rfl⟩
      rw [Multiset.count_eq_zero_of_notMem hn,Nat.cast_zero,zero_mul]
    apply ((bump_injective i).hasSum_iff (f := fun r : Row κ => (r.1.count i : ℂ)*f r) hz).mp
    refine (h i his).congr_fun fun r => ?_
    simp [bump,Multiset.count_cons_self]
  refine (hasSum_sum hi).congr_fun fun r => ?_
  simp [countOn,Finset.sum_mul]

/-- Applying the one-site reindexing twice also accounts for the case i = j. -/
theorem count_second (S : Finset κ) (f : Row κ → ℂ) (b : κ → κ → ℂ)
    (h : ∀ i ∈ S, ∀ j ∈ S, HasSum (fun r => ((r.1.count j : ℂ)+1) *
      (((bump j r).1.count i : ℂ)+1) * f (bump i (bump j r))) (b i j)) :
    HasSum (fun r => ((countOn S r : ℂ)*((countOn S r : ℂ)-1))*f r)
      (∑ i ∈ S, ∑ j ∈ S, b i j) := by
  let F := fun r => ((countOn S r : ℂ)-1)*f r
  rw [show (fun r => ((countOn S r : ℂ)*((countOn S r : ℂ)-1))*f r) =
      (fun r => (countOn S r : ℂ)*F r) by funext r; exact mul_assoc _ _ _]
  apply count_first S F (fun i => ∑ j ∈ S, b i j)
  intro i hi
  have hj := count_first S (fun r => ((r.1.count i : ℂ)+1) * f (bump i r))
    (b i) (fun j hjs => (h i hi j hjs).congr_fun (fun _ => (mul_assoc _ _ _).symm))
  refine hj.congr_fun fun r => ?_
  simp only [F,count_bump hi,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact mul_left_comm _ _ _

theorem count_full [Fintype κ] (r : Row κ) : countOn Finset.univ r = r.1.card :=
  Multiset.sum_count_eq_card fun _ _ => Finset.mem_univ _

#print axioms count_first
#print axioms count_second
#print axioms count_full
end ADM.Quantum.Osgood
