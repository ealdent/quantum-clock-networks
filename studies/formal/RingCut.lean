import Formal.RingGraph

/-!
Low-cost connected covers leave a single one-link endpoint, or the two
endpoints of the unique internal sensing edge. In the latter case their
Bell links must run to the remaining vertices and must be distinct.
-/
namespace RingCut
open RingGraph Finset

variable {E L : Type*} [Fintype E] [DecidableEq E] [Fintype L]
variable {X : Links E L} {C : Finset E} {R : RingHaar.Ring E}

def Idle (X : Links E L) (a : E) := ∀ l, ¬hit X a l

/-- A unique indexed link leaves a and ends outside the removed endpoints. -/
structure Exit (X : Links E L) (a : E) (W : Finset E) (l : L) : Prop where
  only : ∀ j, hit X a j → j = l
  out : ∃ b, b ∉ W ∧ across X l a b

def OneCut (R : RingHaar.Ring E) (X : Links E L) :=
  ∃ a l, Idle X (R.next.symm a) ∧ Idle X (R.next a) ∧ Exit X a {a} l

def TwoCut (R : RingHaar.Ring E) (X : Links E L) :=
  5 ≤ Fintype.card E ∧ ∃ a l k, l ≠ k ∧ Idle X (R.next.symm a) ∧
    Idle X (R.next (R.next a)) ∧ Exit X a {a,R.next a} l ∧ Exit X (R.next a) {a,R.next a} k

omit [Fintype E] [Fintype L] [DecidableEq E] in
theorem touches {a b : E} {l : L} (h : across X l a b) : hit X a l ∧ hit X b l := by
  rcases h with h|h <;> simp [hit,h]

omit [Fintype E] in
theorem idle (all : internal X C = univ) {a : E} (out : a ∉ C) : Idle X a := by
  intro l h
  have both := (mem_filter.mp (show l ∈ internal X C by rw [all]; exact mem_univ _)).2
  exact out (h.elim (fun e => e ▸ both.1) (fun e => e ▸ both.2))

omit [Fintype E] in
theorem leave (conn : Connected X C) (two : 2 ≤ C.card)
    {a : E} (ha : a ∈ C) (leaf : Leaf X a) :
    ∃ l, (∀ j, hit X a j → j = l) ∧ ∃ b ∈ C, b ≠ a ∧ across X l a b := by
  obtain ⟨v,hv,b,hb,ne,l,e⟩ := conn {a} (singleton_nonempty _) (singleton_subset_iff.mpr ha)
    (fun h => by rw [← h,card_singleton] at two; omega)
  rw [mem_singleton] at hv
  subst v
  have h := (touches e).1
  refine ⟨l,?_,b,hb,by simpa using ne,e⟩
  intro j hj
  exact card_le_one.mp leaf.le _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
    _ (mem_filter.mpr ⟨mem_univ _,h⟩)

omit [Fintype E] [Fintype L] [DecidableEq E] in
theorem across_other {a b c : E} {l : L} (e : across X l a b)
    (h : hit X c l) (ne : c ≠ a) : b = c := by
  rcases e with e|e <;> simp [hit,e,Ne.symm ne] at h <;> exact h

omit [Fintype E] [Fintype L] in
theorem distinct (conn : Connected X C) (three : 3 ≤ C.card)
    {a b : E} (ha : a ∈ C) (hb : b ∈ C) (ne : a ≠ b)
    {l k : L} (ua : ∀ j, hit X a j → j = l) (ub : ∀ j, hit X b j → j = k)
    (hl : hit X a l) (hk : hit X b k) : l ≠ k := by
  rintro rfl
  have sub : ({a,b} : Finset E) ⊆ C := insert_subset ha (singleton_subset_iff.mpr hb)
  obtain ⟨x,hx,y,_,out,t,e⟩ := conn {a,b} (by simp) sub
    (fun h => by rw [← h,card_pair ne] at three; omega)
  simp only [mem_insert,mem_singleton] at hx out
  rcases hx with rfl|rfl
  · have eq := ua t (touches e).1
    subst t
    exact out (Or.inr (across_other e hk ne.symm))
  · have eq := ub t (touches e).1
    subst t
    exact out (Or.inl (across_other e hl ne))

omit [Fintype E] in
theorem pair_exits (conn : Connected X C) (three : 3 ≤ C.card)
    {a b : E} (ha : a ∈ C) (hb : b ∈ C) (ne : a ≠ b)
    (la : Leaf X a) (lb : Leaf X b) :
    ∃ l k, l ≠ k ∧ Exit X a {a,b} l ∧ Exit X b {a,b} k := by
  obtain ⟨l,ua,x,_,xa,ax⟩ := leave conn (by omega) ha la
  obtain ⟨k,ub,y,_,yb,by'⟩ := leave conn (by omega) hb lb
  have lk := distinct conn three ha hb ne ua ub (touches ax).1 (touches by').1
  have xb : x ≠ b := fun h => lk (ub _ (h ▸ (touches ax).2))
  have ya : y ≠ a := fun h => lk.symm (ua _ (h ▸ (touches by').2))
  exact ⟨l,k,lk,⟨ua,x,by simp [xa,xb],ax⟩,⟨ub,y,by simp [ya,yb],by'⟩⟩

omit [Fintype E] [Fintype L] in
theorem engaged (R : RingHaar.Ring E) {a : E} (ha : a ∈ C)
    (no : ¬(R.next.symm a ∉ C ∧ R.next a ∉ C)) :
    ∃ t ∈ inside R C, a = t ∨ a = R.next t := by
  by_cases h : R.next a ∈ C
  · exact ⟨a,mem_filter.mpr ⟨ha,h⟩,Or.inl rfl⟩
  have prev : R.next.symm a ∈ C := by by_contra out; exact no ⟨out,h⟩
  exact ⟨R.next.symm a,mem_filter.mpr ⟨prev,by simpa using ha⟩,
    Or.inr (R.next.apply_symm_apply a).symm⟩

omit [Fintype E] [Fintype L] in
theorem isolated_pair (small : (inside R C).card ≤ 1) {t : E}
    (ht : t ∈ inside R C) (ne : t ≠ R.next t) :
    R.next.symm t ∉ C ∧ R.next (R.next t) ∉ C := by
  constructor
  · intro h
    have hp : R.next.symm t ∈ inside R C := mem_filter.mpr ⟨h,by
      rw [R.next.apply_symm_apply]; exact (mem_filter.mp ht).1⟩
    have eq := card_le_one.mp small _ hp _ ht
    exact ne ((R.next.apply_symm_apply t).symm.trans (congrArg R.next eq))
  · intro h
    exact ne (card_le_one.mp small _ ht _
      (mem_filter.mpr ⟨(mem_filter.mp ht).2,h⟩))

theorem classify (many : 4 ≤ Fintype.card E) (cov : Covers R C) (conn : Connected X C)
    (low : Fintype.card L < (Fintype.card E + 1)/2) : OneCut R X ∨ TwoCut R X := by
  obtain ⟨size,count,small,all⟩ := saturated many cov conn low
  have two : 2 ≤ C.card := by omega
  by_cases one : OneCut R X
  · exact Or.inl one
  right
  have endpoint (a : E) (ha : a ∈ C) (l : Leaf X a) :
      ∃ t ∈ inside R C, a = t ∨ a = R.next t := by
    apply engaged R ha
    intro h
    obtain ⟨k,uk,b,_,ne,e⟩ := leave conn two ha l
    exact one ⟨a,k,idle all h.1,idle all h.2,uk,b,by simpa using ne,e⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨a,ha,_,la⟩ := other_leaf conn two count v hv
  obtain ⟨b,hb,ne,lb⟩ := other_leaf conn two count a ha
  obtain ⟨t,ht,e⟩ := endpoint a ha la
  obtain ⟨u,hu,f⟩ := endpoint b hb lb
  have tu := card_le_one.mp small _ hu _ ht
  subst u
  have both : Leaf X t ∧ Leaf X (R.next t) ∧ t ≠ R.next t := by
    rcases e with rfl|e <;> rcases f with f|f <;> grind
  have g := card_pos.mpr (show (inside R C).Nonempty from ⟨t,ht⟩)
  have d := count_internal cov
  have big : 5 ≤ Fintype.card E := by omega
  obtain ⟨j,k,jk,hj,hk⟩ := pair_exits conn (by omega) (mem_filter.mp ht).1
    (mem_filter.mp ht).2 both.2.2 both.1 both.2.1
  have ext := isolated_pair small ht both.2.2
  exact ⟨big,t,j,k,jk,idle all ext.1,idle all ext.2,hj,hk⟩

end RingCut
