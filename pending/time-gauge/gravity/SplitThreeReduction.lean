import SplitThreeLeibniz

/-! # Six surviving terms for three normals at order twenty-two -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
variable {n : ℕ}

theorem act_zero (X : End) : Repeat.act (0 : End) X = 0 := by
  rw [act_flip,map_zero,neg_zero]

theorem act_add (X Y Z : End) :
    Repeat.act (X+Y) Z = Repeat.act X Z + Repeat.act Y Z := by
  rw [act_flip,map_add,act_flip Z X,act_flip Z Y]
  abel

theorem clip {a b : ℕ} {X Y : End}
    (hx : part a X = 0) (hy : part b Y = 0) (m : ℕ) (I : Finset ℕ)
    (hi : I ⊆ range (m+1))
    (hs : ∀ k, k ≤ m → k < a → m-k < b → k ∈ I) :
    part m (Repeat.act X Y) =
      ∑ k ∈ I, Repeat.act (part k X) (part (m-k) Y) := by
  rw [part_act]
  symm
  refine sum_subset hi fun k hk ho => ?_
  by_cases h : a ≤ k
  · rw [part_zero hx h,act_zero]
  have h' : b ≤ m-k := not_lt.mp fun h' =>
    ho (hs k (Nat.le_of_lt_succ (mem_range.mp hk)) (not_le.mp h) h')
  rw [part_zero hy h',map_zero]

theorem pair_bound {X Y : End} (hx : part 9 X = 0) (hy : part 9 Y = 0) :
    part 17 (Repeat.act X Y) = 0 := by
  rw [clip hx hy 17 ∅ (empty_subset _) (by intros; omega),sum_empty]

theorem sixteen {X Y : End} (hx : part 9 X = 0) (hy : part 9 Y = 0) :
    part 16 (Repeat.act X Y) = Repeat.act (part 8 X) (part 8 Y) := by
  rw [clip hx hy 16 {8} (by decide) (by simp;omega),sum_singleton]

theorem fifteen {X Y : End} (hx : part 9 X = 0) (hy : part 9 Y = 0) :
    part 15 (Repeat.act X Y) = Repeat.act (part 8 X) (part 7 Y)
      - Repeat.act (part 8 Y) (part 7 X) := by
  rw [clip hx hy 15 {8,7} (by decide) (by simp;omega),
    sum_insert (by decide),sum_singleton,act_flip (part 7 X),sub_eq_add_neg]

theorem fourteen {X Y : End} (hx : part 9 X = 0) (hy : part 9 Y = 0) :
    part 14 (Repeat.act X Y) = Repeat.act (part 8 X) (part 6 Y)
      - Repeat.act (part 8 Y) (part 6 X) + Repeat.act (part 7 X) (part 7 Y) := by
  rw [clip hx hy 14 {7,8,6} (by decide) (by simp;omega),
    sum_insert (by decide),sum_insert (by decide),sum_singleton,act_flip (part 6 X),add_comm,
    sub_eq_add_neg]

theorem twenty_two {X Y : End} (hx : part 9 X = 0) (hy : part 16 Y = 0) :
    part 22 (Repeat.act X Y) =
      Repeat.act (part 8 X) (part 14 Y) + Repeat.act (part 7 X) (part 15 Y) := by
  rw [clip hx hy 22 {8,7} (by decide) (by simp;omega),
    sum_insert (by decide),sum_singleton]

#print axioms act_zero
#print axioms act_add
#print axioms clip
#print axioms pair_bound
#print axioms sixteen
#print axioms fifteen
#print axioms fourteen
#print axioms twenty_two

end ADM.Split.Three
