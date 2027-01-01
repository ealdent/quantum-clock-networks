import LapseBudgetRoute

/-! # Only positive boundary terms are discarded on finite cubes -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {k : Mode} {i : Axis} {r u v p q x y A C b : ℝ}

def cube (n : ℕ) : Finset Mode :=
  Fintype.piFinset (fun _ => Finset.range (n+1))

theorem mem {n : ℕ} : k ∈ cube n ↔ ∀ j, k j ≤ n := by
  simp only [cube,Fintype.mem_piFinset,Finset.mem_range,Nat.lt_succ_iff]

theorem fit (s : Finset Mode) : ∃ n, s ⊆ cube n := by
  refine ⟨s.sup rank,?_⟩
  intro k hk
  apply mem.mpr
  intro j
  exact (Finset.single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    (Finset.le_sup (f:=rank) hk)

theorem inject (i : Axis) : Function.Injective (fun k : Mode => next k i) :=
  fun _ _ h => add_right_cancel h

theorem before {n : ℕ} (hk : k ∈ cube n) (hi : k i ≠ 0) :
    k ∈ (cube n).image (fun l => next l i) := by
  let l := Function.update k i (k i - 1)
  refine Finset.mem_image.mpr ⟨l,mem.mpr ?_,?_⟩
  · intro j
    have he := mem.mp hk j
    by_cases h : j = i
    · subst j
      simpa [l] using (Nat.sub_le (k i) 1).trans he
    simpa [l,h] using he
  funext j
  by_cases h : j = i
  · subst j
    simp [l,next,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
  simp [next,l,h]

theorem incoming (n : ℕ) (i : Axis) {f : Mode → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ cube n, share k i * f k ≤ ∑ k ∈ cube n, share (next k i) i * f (next k i) := by
  let z := (cube n).image (fun l => next l i)
  have hi := (inject i).injOn (s:=↑(cube n))
  have hsub : (cube n).filter (· ∈ z) ⊆ z := fun _ h => (Finset.mem_filter.mp h).2
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k => share k i * f k) hsub
    (fun k _ _ => mul_nonneg (share_nonneg k i) (hf k))
  rw [Finset.sum_filter_of_ne ?_] at he
  · exact he.trans_eq (Finset.sum_image hi)
  intro k hk h
  exact before hk (fun he => h (by simp [share,he]))

theorem more (n : ℕ) (i : Axis) {f : Mode → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hs : Summable f) : ∑ k ∈ cube n, f (next k i) ≤ ∑' k, f k := by
  rw [← Finset.sum_image ((inject i).injOn (s:=↑(cube n))) (f:=f)]
  exact hs.sum_le_tsum _ fun k _ => hf k
#print axioms mem
#print axioms fit
#print axioms inject
#print axioms before
#print axioms incoming
#print axioms more

end ADM.LapseShell.Budget
