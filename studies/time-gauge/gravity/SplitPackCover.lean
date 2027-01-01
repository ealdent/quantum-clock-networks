import SplitPackBase

/-! # Packing tuple indices and covering their sites -/
noncomputable section
namespace ADM.Split.Pack
open SplitLimit Cost Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {k n : ℕ}

variable (x : Fin k → Site n)

/-- The overlap neighborhood, counted in indices even for repeated centers. -/
def indicesNear (i : Fin k) : Finset (Fin k) :=
  univ.filter (fun l => x l ∈ overlaps (x i))

theorem mem_indicesNear (i l : Fin k) :
    l ∈ indicesNear x i ↔ x l ∈ overlaps (x i) := by
  simp only [indicesNear,mem_filter,mem_univ,true_and]

theorem self_near (i : Fin k) : i ∈ indicesNear x i :=
  (mem_indicesNear x i i).mpr (mem_ball.mpr (Within.refl 4 (x i)))

theorem near_size (i : Fin k) :
    2 ≤ (indicesNear x i).card + if i ∈ isolates x then 1 else 0 := by
  split
  · exact Nat.succ_le_succ (card_pos.mpr ⟨i,self_near x i⟩)
  next h =>
    rw [mem_isolates] at h
    push Not at h
    obtain ⟨l,hli,hl⟩ := h
    exact one_lt_card.mpr ⟨l,(mem_indicesNear x i l).mpr hl,i,self_near x i,hli⟩

/-- At most one index per disjoint neighborhood can be lost to isolation. -/
theorem packing_size {D : Finset (Fin k)}
    (hd : (D : Set (Fin k)).PairwiseDisjoint (indicesNear x)) :
    2 * D.card ≤ k + (isolates x).card := by
  calc
    2 * D.card = ∑ _i ∈ D, 2 := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ D, ((indicesNear x i).card + if i ∈ isolates x then 1 else 0) :=
      sum_le_sum (fun i _ => near_size x i)
    _ ≤ _ := by
      rw [sum_add_distrib,←card_biUnion hd,←card_filter]
      exact Nat.add_le_add (by simpa using card_le_univ (D.biUnion (indicesNear x)))
        (card_le_card (fun _ h => (mem_filter.mp h).2))

/-- Choose a largest packing in the finite index set. Maximality forces each
index neighborhood to meet one of the chosen neighborhoods. -/
theorem cover_exists :
    ∃ D : Finset (Fin k), 2 * D.card ≤ k + (isolates x).card ∧
      ∀ l, ∃ i ∈ D, x l ∈ ball 8 (x i) := by
  classical
  let P := fun D : Finset (Fin k) => (D : Set (Fin k)).PairwiseDisjoint (indicesNear x)
  have h₀ : (univ.filter P).Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i hi
    exact False.elim (notMem_empty i hi)
  obtain ⟨D,hD,hmax⟩ := exists_max_image _ Finset.card h₀
  have hd : P D := (mem_filter.mp hD).2
  refine ⟨D,packing_size x hd,fun l => ?_⟩
  by_contra! h
  have hl : l ∉ D := fun hl => h l hl (mem_ball.mpr (Within.refl 8 _))
  have sep (i : Fin k) (hi : i ∈ D) : Disjoint (indicesNear x i) (indicesNear x l) := by
    apply disjoint_left.mpr
    intro m hm hn
    have him : Within 4 (x i) (x m) := mem_ball.mp ((mem_indicesNear x i m).mp hm)
    have hlm : Within 4 (x l) (x m) := mem_ball.mp ((mem_indicesNear x l m).mp hn)
    exact h i hi (mem_ball.mpr (him.add hlm.symm))
  have hin : P (insert l D) := by
    intro i hi j hj hij
    rcases mem_insert.mp hi with rfl | hiD <;> rcases mem_insert.mp hj with rfl | hjD
    · exact False.elim (hij rfl)
    · exact (sep j hjD).symm
    · exact sep i hiD
    · exact hd hiD hjD hij
  have hbad := hmax _ (mem_filter.mpr ⟨mem_univ _,hin⟩)
  rw [card_insert_of_notMem hl] at hbad
  exact Nat.not_succ_le_self _ hbad

#print axioms mem_indicesNear
#print axioms self_near
#print axioms near_size
#print axioms packing_size
#print axioms cover_exists
end ADM.Split.Pack
