import Formal.RingHaar

/-!
The extremal graph calculation counts *indexed* links, so parallel
pairs still cost separately. A cut definition of connectedness avoids
any assumption that the original auxiliary graph is simple or a tree.
-/
namespace RingGraph
open Finset

variable {E L : Type*} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]

abbrev Links (E L : Type*) := L → E × E
def hit (X : Links E L) (a : E) (l : L) := (X l).1 = a ∨ (X l).2 = a
instance (X : Links E L) (a : E) (l : L) : Decidable (hit X a l) := by unfold hit; infer_instance

def across (X : Links E L) (l : L) (a b : E) := X l = (a,b) ∨ X l = (b,a)
def incident (X : Links E L) (a : E) := univ.filter (hit X a)
def internal (X : Links E L) (C : Finset E) :=
  univ.filter (fun i => (X i).1 ∈ C ∧ (X i).2 ∈ C)

def Connected (X : Links E L) (C : Finset E) :=
  ∀ W : Finset E, W.Nonempty → W ⊆ C → W ≠ C →
    ∃ a ∈ W, ∃ b ∈ C, b ∉ W ∧ ∃ l, across X l a b

def Covers (R : RingHaar.Ring E) (C : Finset E) := ∀ i, i ∈ C ∨ R.next i ∈ C

def inside (R : RingHaar.Ring E) (C : Finset E) :=
  C.filter fun i => R.next i ∈ C

variable {X : Links E L} {C : Finset E} {R : RingHaar.Ring E}

omit [Fintype E] [DecidableEq L] in
theorem inside_mono {W : Finset E} (sub : W ⊆ C) : internal X W ⊆ internal X C := by
  intro i hi
  obtain ⟨_,h,k⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,sub h,sub k⟩

omit [Fintype E] [DecidableEq L] in
theorem grow {W : Finset E} (a : E) (ha : a ∈ W) (b : E) (hb : b ∉ W)
    {l : L} (e : across X l a b) :
    (internal X W).card < (internal X (insert b W)).card := by
  apply card_lt_card
  refine ⟨inside_mono (subset_insert _ _),fun h => ?_⟩
  have d : l ∈ internal X (insert b W) := by
    rcases e with e|e <;> simp [internal,e,ha]
  have g := h d
  rcases e with e|e <;> simp [internal,e,hb] at g

omit [Fintype E] [DecidableEq L] in
theorem necessary (conn : Connected X C) (ne : C.Nonempty) :
    C.card ≤ (internal X C).card + 1 := by
  have chain (n : ℕ) (h : n < C.card) :
      ∃ W : Finset E, W ⊆ C ∧ W.card = n+1 ∧ n ≤ (internal X W).card := by
    induction n with
    | zero =>
      obtain ⟨a,ha⟩ := ne
      exact ⟨{a},singleton_subset_iff.mpr ha,card_singleton _,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨W,sub,w,k⟩ := ih (by omega)
      obtain ⟨a,ha,b,hb,out,l,e⟩ := conn W (card_pos.mp (by omega)) sub
        (fun eq => by rw [eq] at w; omega)
      exact ⟨insert b W,insert_subset hb sub,by rw [card_insert_of_notMem out,w],
        Nat.succ_le_of_lt (lt_of_le_of_lt k (grow a ha b out e))⟩
  have pos := card_pos.mpr ne
  obtain ⟨W,sub,_,k⟩ := chain (C.card-1) (by omega)
  have le := k.trans (card_le_card (inside_mono sub))
  omega

omit [Fintype L] [DecidableEq L] in
theorem count_internal (cov : Covers R C) :
    Fintype.card E + (inside R C).card = 2*C.card := by
  let T := univ.filter fun i => R.next i ∈ C
  have size : T.card = C.card := by
    refine Finset.card_bij (fun i _ => R.next i) ?_ ?_ ?_
    · intro i hi; exact (mem_filter.mp hi).2
    · intro i _ j _ eq; exact R.next.injective eq
    · intro i hi; exact ⟨R.next.symm i,by simp [T,hi],R.next.apply_symm_apply _⟩
  have full : C ∪ T = univ := eq_univ_of_forall (fun i => mem_union.mpr
    ((cov i).imp_right fun h => mem_filter.mpr ⟨mem_univ _,h⟩))
  have overlap : C ∩ T = inside R C := by ext; simp [T,inside]
  have e := card_union_add_card_inter C T
  rw [full,overlap,card_univ,size] at e
  omega

omit [DecidableEq L] in
theorem saturated (many : 4 ≤ Fintype.card E) (cov : Covers R C) (conn : Connected X C)
    (low : Fintype.card L < (Fintype.card E + 1)/2) :
    C.card = (Fintype.card E + 1)/2 ∧ Fintype.card L + 1 = C.card ∧
    (inside R C).card ≤ 1 ∧ internal X C = univ := by
  have d := count_internal cov
  have b := necessary conn (card_pos.mp (by omega))
  have z : (internal X C).card ≤ Fintype.card L := card_le_univ _
  exact ⟨by omega,by omega,by omega,eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ]; omega)⟩

omit [Fintype E] [DecidableEq L] in
theorem degrees (X : Links E L) (C : Finset E) :
    ∑ a ∈ C, (incident X a).card ≤ 2 * Fintype.card L := by
  calc
    _ = ∑ a ∈ C, ∑ l : L, if hit X a l then 1 else 0 := by
      simp [incident,Finset.sum_boole]
    _ ≤ ∑ a ∈ C, ∑ l : L,
        ((if a = (X l).1 then 1 else 0) + if a = (X l).2 then 1 else 0) := by
      refine sum_le_sum fun a _ => sum_le_sum fun l _ => ?_
      unfold hit
      split_ifs <;> first | omega | grind
    _ ≤ ∑ _ : L, 2 := by
      rw [Finset.sum_comm]
      refine sum_le_sum fun l _ => ?_
      rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
      split_ifs <;> omega
    _ = _ := by simp [mul_comm]

omit [Fintype E] [DecidableEq L] in
theorem used (conn : Connected X C) (two : 2 ≤ C.card) (a : E) (ha : a ∈ C) :
    1 ≤ (incident X a).card := by
  obtain ⟨v,hv,b,_,_,l,e⟩ := conn {a} (singleton_nonempty _) (singleton_subset_iff.mpr ha)
    (fun h => by rw [← h,card_singleton] at two; omega)
  rw [mem_singleton] at hv
  apply card_pos.mpr
  refine ⟨l,?_⟩
  rcases e with e|e <;> simp [incident,hit,e,hv]

def Leaf (X : Links E L) (a : E) := (incident X a).card = 1

omit [Fintype E] [DecidableEq L] in
theorem other_leaf (conn : Connected X C) (two : 2 ≤ C.card)
    (count : Fintype.card L + 1 = C.card) (a : E) (ha : a ∈ C) :
    ∃ b ∈ C, b ≠ a ∧ Leaf X b := by
  by_contra! bad
  have low : ∑ _b ∈ C.erase a, 2 ≤ ∑ b ∈ C.erase a, (incident X b).card := by
    refine sum_le_sum fun b hb => ?_
    obtain ⟨ne,mem⟩ := mem_erase.mp hb
    have h := bad b mem ne
    unfold Leaf at h
    have u := used conn two b mem
    omega
  have all := degrees X C
  rw [← sum_erase_add _ _ ha] at all
  rw [sum_const,smul_eq_mul,card_erase_of_mem ha] at low
  have h := used conn two a ha
  omega

end RingGraph
