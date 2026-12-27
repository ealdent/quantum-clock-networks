import Std

/-!
Finite local records and memories. A stack is indexed by its trials.
Local exclusivity means agreement of memory and disagreement of record,
using the entire stack at a site. A listing is earliest first. Its next
site's memory is determined by the records already listed.

No physics or probability assumptions enter this combinatorial result.
When applying it to physical trials one must justify which histories can
be stacked and which local controls can jointly read those memories.
-/
namespace LocalConflict
variable {V H T : Type} {R M : V → Type}
structure Model (V H : Type) (R M : V → Type) where
  record : (i : V) → H → R i
  read : (i : V) → R i → M i

namespace Model
variable (D : Model V H R M)

def memory (i : V) (a : H) := D.read i (D.record i a)

def Exclusive (i : V) (a b : H) :=
  D.memory i a = D.memory i b ∧ D.record i a ≠ D.record i b

def Single := ∀ a b : H, a ≠ b → ∃ i, D.Exclusive i a b

def Only (i : V) (a b : H) :=
  D.Exclusive i a b ∧ ∀ j, D.Exclusive j a b → j = i

def Edge (i j : V) :=
  ∃ a b, D.Only i a b ∧ D.memory j a ≠ D.memory j b

def StackExclusive (i : V) (a b : T → H) :=
  (∀ t, D.memory i (a t) = D.memory i (b t)) ∧
  ∃ t, D.record i (a t) ≠ D.record i (b t)

def Collision (a b : T → H) :=
  a ≠ b ∧ ∀ i, ¬ D.StackExclusive i a b

theorem local_alternative (a b : T → H) (i : V) :
    ¬ D.StackExclusive i a b ↔
    (∀ t, D.record i (a t) = D.record i (b t)) ∨
    ∃ t, D.memory i (a t) ≠ D.memory i (b t) := by
  constructor
  · intro none
    by_cases h : ∃ t, D.memory i (a t) ≠ D.memory i (b t)
    · exact .inr h
    · have same (t) : D.memory i (a t) = D.memory i (b t) :=
        Classical.byContradiction fun diff => h ⟨t,diff⟩
      exact .inl fun t => Classical.byContradiction fun diff => none ⟨same,t,diff⟩
  · rintro (same | ⟨t,changed⟩) ⟨eq,u,diff⟩
    · exact diff (same u)
    · exact changed (eq t)

/-- More generally each pair can be exclusive at several sites, as long
as every such site has a memory change somewhere in the family. -/
theorem covered (a b : T → H) (diff : a ≠ b)
    (cover : ∀ i t, D.Exclusive i (a t) (b t) →
      ∃ u, D.memory i (a u) ≠ D.memory i (b u)) : D.Collision a b := by
  refine ⟨diff,?_⟩
  rintro i ⟨same,t,changed⟩
  obtain ⟨u,hu⟩ := cover i t ⟨same t,changed⟩
  exact hu (same u)

/-- One selected pair per source. Every source is reached by a memory change. -/
theorem stacked (s : T → V) (a b : T → H) (first : T)
    (only : ∀ t, D.Only (s t) (a t) (b t))
    (hit : ∀ t, ∃ u, D.memory (s t) (a u) ≠ D.memory (s t) (b u)) :
    D.Collision a b := by
  apply D.covered
  · intro h
    exact (only first).1.2 (congrArg (D.record (s first)) (congrFun h first))
  · intro i t ex
    rw [(only t).2 i ex]
    exact hit t

/-- A cycle is recovered by taking next to be cyclic rotation. -/
theorem cycle (s : T → V) (next : T → T) (first : T)
    (onto : ∀ t, ∃ u, next u = t)
    (arcs : ∀ t, D.Edge (s t) (s (next t))) :
    ∃ a b : T → H, D.Collision a b := by
  let a t := Classical.choose (arcs t)
  let b t := Classical.choose (Classical.choose_spec (arcs t))
  have pair (t) : D.Only (s t) (a t) (b t) ∧
      D.memory (s (next t)) (a t) ≠ D.memory (s (next t)) (b t) :=
    Classical.choose_spec (Classical.choose_spec (arcs t))
  refine ⟨a,b,D.stacked s a b first (fun t => (pair t).1) ?_⟩
  intro t
  obtain ⟨u,rfl⟩ := onto t
  exact ⟨u,(pair u).2⟩

/-- The record on every site outside K is unchanged. -/
def Outside (K : V → Prop) (a b : H) :=
  ∀ i, ¬ K i → D.record i a = D.record i b

def Ready (K : V → Prop) (i : V) :=
  ∀ a b, D.Outside K a b → D.memory i a = D.memory i b

def Blocked (K : V → Prop) :=
  (∃ i, K i) ∧ ∀ i, K i → ∃ a b, D.Outside K a b ∧ D.memory i a ≠ D.memory i b

def Changed (a b : T → H) (i : V) :=
  ∃ t, D.record i (a t) ≠ D.record i (b t)

theorem collision_block (single : D.Single) {a b : T → H} (hit : D.Collision a b) :
    D.Blocked (D.Changed a b) := by
  constructor
  · apply Classical.byContradiction
    intro none
    apply hit.1
    funext t
    apply Classical.byContradiction
    intro diff
    obtain ⟨i,ex⟩ := single _ _ diff
    exact none ⟨i,t,ex.2⟩
  · rintro i ⟨t,diff⟩
    rcases (D.local_alternative a b i).mp (hit.2 i) with same | ⟨u,hu⟩
    · exact False.elim (diff (same t))
    · exact ⟨a u,b u,fun j hj => Classical.byContradiction fun h => hj ⟨u,h⟩,hu⟩

/-- One trial per blocked site suffices. -/
theorem block_collision {K : V → Prop} (block : D.Blocked K) :
    ∃ a b : Subtype K → H, D.Collision a b := by
  let a (i : Subtype K) := Classical.choose (block.2 i i.property)
  let b (i : Subtype K) := Classical.choose (Classical.choose_spec (block.2 i i.property))
  have pair (i : Subtype K) : D.Outside K (a i) (b i) ∧
      D.memory i (a i) ≠ D.memory i (b i) :=
    Classical.choose_spec (Classical.choose_spec (block.2 i i.property))
  refine ⟨a,b,?_,?_⟩
  · obtain ⟨i,hi⟩ := block.1
    intro eq
    exact (pair ⟨i,hi⟩).2 (congrArg (D.memory i) (congrFun eq ⟨i,hi⟩))
  · intro i
    apply (D.local_alternative a b i).mpr
    by_cases hi : K i
    · exact .inr ⟨⟨i,hi⟩,(pair ⟨i,hi⟩).2⟩
    · exact .inl fun t => (pair t).1 i hi

def Safe := ∀ (T : Type) (a b : T → H), ¬ D.Collision a b

theorem safe_iff (single : D.Single) : D.Safe ↔ ∀ K, ¬ D.Blocked K := by
  constructor
  · intro safe K h
    obtain ⟨a,b,hit⟩ := D.block_collision h
    exact safe _ a b hit
  · intro noblock _ _ _ hit
    exact noblock _ (D.collision_block single hit)

theorem safe_single (safe : D.Safe) : D.Single := by
  intro a b diff
  apply Classical.byContradiction
  intro no
  apply safe Unit (fun _ => a) (fun _ => b)
  refine ⟨fun eq => diff (congrFun eq ()),?_⟩
  rintro i ⟨same,t,changed⟩
  exact no ⟨i,same t,changed⟩

/-- Each next memory is fixed by the records of sites already removed. -/
def Serial : List V → Prop
  | [] => True
  | i::rest => D.Ready (fun j => j ∈ i::rest) i ∧ Serial rest

theorem ready_smaller {K L : V → Prop} {i : V} (ready : D.Ready L i)
    (sub : ∀ j, K j → L j) : D.Ready K i := by
  intro a b same
  exact ready a b (fun j outside => same j (fun hj => outside (sub j hj)))

theorem serial_unblocked {w : List V} (ok : D.Serial w) {K : V → Prop}
    (contained : ∀ j, K j → j ∈ w) : ¬ D.Blocked K := by
  intro block
  induction w with
  | nil =>
    obtain ⟨i,hi⟩ := block.1
    exact List.not_mem_nil (contained i hi)
  | cons i t ih =>
    rw [Serial] at ok
    by_cases hi : K i
    · obtain ⟨a,b,same,diff⟩ := block.2 i hi
      exact diff (D.ready_smaller ok.1 contained a b same)
    · refine ih ok.2 ?_
      intro j hj
      exact (List.mem_cons.mp (contained j hj)).resolve_left (fun eq => hi (eq ▸ hj))

theorem find_ready (clear : ∀ K, ¬ D.Blocked K) (K : V → Prop)
    (ne : ∃ i, K i) : ∃ i, K i ∧ D.Ready K i := by
  apply Classical.byContradiction
  intro no
  apply clear K
  refine ⟨ne,?_⟩
  intro i hi
  apply Classical.byContradiction
  intro none
  apply no
  exact ⟨i,hi,fun a b same => Classical.byContradiction fun diff => none ⟨a,b,same,diff⟩⟩

theorem build_serial (clear : ∀ K, ¬ D.Blocked K) (L : List V) :
    ∃ w, L.Perm w ∧ D.Serial w := by
  classical
  suffices build : ∀ n : Nat, ∀ t : List V, t.length ≤ n →
      ∃ w, t.Perm w ∧ D.Serial w from build L.length L (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro t hlen
    have eq : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst t
    exact ⟨[],List.Perm.refl _,trivial⟩
  | succ n ih =>
    intro t len
    cases t with
    | nil => exact ⟨[],List.Perm.refl _,trivial⟩
    | cons x t =>
      obtain ⟨i,mem,ready⟩ := D.find_ready clear (fun j => j ∈ x::t) ⟨x,by simp⟩
      obtain ⟨u,p,ok⟩ := ih ((x::t).erase i)
        (by rw [List.length_erase_of_mem mem]; omega)
      have perm := (List.perm_cons_erase mem).trans (p.cons i)
      refine ⟨i::u,perm,?_⟩
      rw [Serial]
      exact ⟨D.ready_smaller ready (fun _ h => perm.symm.subset h),ok⟩

/-- A finite enumeration L without repetitions suffices. The result
also holds when the enumeration has repetitions. -/
theorem safe_serial (L : List V) (full : ∀ i, i ∈ L) :
    D.Safe ↔ D.Single ∧ ∃ w, L.Perm w ∧ D.Serial w := by
  constructor
  · intro safe
    have single := D.safe_single safe
    exact ⟨single,D.build_serial ((D.safe_iff single).mp safe) L⟩
  · rintro ⟨single,w,perm,ok⟩
    exact (D.safe_iff single).mpr fun _ => D.serial_unblocked ok
      (fun i _ => perm.subset (full i))

/-- For a fixed finite set of sites, checking stacks with one trial per
site suffices under single-trial exclusivity. -/
theorem bounded_test (single : D.Single) :
    D.Safe ↔ ∀ a b : V → H, ¬ D.Collision a b := by
  constructor
  · exact fun safe => safe V
  · intro test
    apply (D.safe_iff single).mpr
    intro K block
    obtain ⟨a,b,hit⟩ := D.block_collision block
    obtain ⟨x,hx⟩ := block.1
    classical
    let back (i : V) : Subtype K := if h : K i then ⟨i,h⟩ else ⟨x,hx⟩
    have left (t : Subtype K) : back t.val = t := by simp [back,t.property]
    apply test (fun i => a (back i)) (fun i => b (back i))
    constructor
    · intro eq
      apply hit.1
      funext t
      simpa only [left] using congrFun eq t.val
    · rintro i ⟨same,t,diff⟩
      apply hit.2 i
      exact ⟨fun u => by simpa only [left] using same u.val,back t,diff⟩

/-- A deterministic local control can depend on the entire stack of
memories at its own site. -/
def Realizes (f : (i : V) → (T → M i) → (T → R i)) (a : T → H) :=
  ∀ i, f i (fun t => D.memory i (a t)) = (fun t => D.record i (a t))

theorem common_control (a b : T → H) :
    D.Collision a b ↔ a ≠ b ∧ ∃ f, D.Realizes f a ∧ D.Realizes f b := by
  classical
  constructor
  · rintro ⟨diff,none⟩
    let f := fun (i : V) (x : T → M i) =>
      if x = (fun t => D.memory i (a t)) then (fun t => D.record i (a t))
      else (fun t => D.record i (b t))
    refine ⟨diff,f,fun i => by simp [f],?_⟩
    intro i
    unfold f
    split
    · next eq =>
      funext t
      apply Classical.byContradiction
      intro changed
      exact none i ⟨fun u => (congrFun eq u).symm,t,changed⟩
    · rfl
  · rintro ⟨diff,f,fa,fb⟩
    refine ⟨diff,?_⟩
    rintro i ⟨same,t,changed⟩
    exact changed (congrFun (((fa i).symm.trans (congrArg (f i) (funext same))).trans
      (fb i)) t)

/-- Every unique-conflict arc points forward in any serial listing.
At the step where j is listed, the source i must already have appeared. -/
theorem edge_forward {i j : V} (edge : D.Edge i j) {p t : List V}
    (full : ∀ x, x ∈ p ++ j::t) (ok : D.Serial (p ++ j::t)) : i ∈ p := by
  obtain ⟨a,b,only,changed⟩ := edge
  suffices prior : ∃ k, k ∈ p ∧ D.Exclusive k a b by
    obtain ⟨k,hk,ex⟩ := prior
    exact (only.2 k ex) ▸ hk
  have step : ∀ u : List V, D.Serial (u ++ j::t) →
      D.Outside (fun x => x ∈ u ++ j::t) a b →
      ∃ k, k ∈ u ∧ D.Exclusive k a b := by
    intro u
    induction u with
    | nil =>
      intro valid outside
      rw [List.nil_append,Serial] at valid
      exact False.elim (changed (valid.1 a b outside))
    | cons x u ih =>
      intro valid outside
      rw [List.cons_append,Serial] at valid
      by_cases eq : D.record x a = D.record x b
      · have equal : D.Outside (fun y => y ∈ u ++ j::t) a b := by
          intro y hy
          by_cases same : y=x
          · exact same.symm ▸ eq
          · exact outside y (fun h => hy ((List.mem_cons.mp h).resolve_left same))
        obtain ⟨k,hk,ex⟩ := ih valid.2 equal
        exact ⟨k,List.mem_cons_of_mem _ hk,ex⟩
      · exact ⟨x,by simp,valid.1 a b outside,eq⟩
  exact step p ok (fun x hx => False.elim (hx (full x)))

theorem reindex {U : Type} {a b : T → H} (hit : D.Collision a b)
    (r : U → T) (onto : ∀ t, ∃ u, r u = t) :
    D.Collision (fun u => a (r u)) (fun u => b (r u)) := by
  constructor
  · intro eq
    apply hit.1
    funext t
    obtain ⟨u,rfl⟩ := onto t
    exact congrFun eq u
  · rintro i ⟨same,u,diff⟩
    apply hit.2 i
    refine ⟨?_,r u,diff⟩
    intro t
    obtain ⟨v,rfl⟩ := onto t
    exact same v

theorem two_changes (i j : V) (a b c d : H)
    (hi : D.memory i a ≠ D.memory i b) (hj : D.memory j c ≠ D.memory j d) :
    ∃ x y, D.memory i x ≠ D.memory i y ∧ D.memory j x ≠ D.memory j y := by
  by_cases ab : D.memory j a = D.memory j b
  · have pick : ∃ z, D.memory j a ≠ D.memory j z := by
      by_cases h : D.memory j a = D.memory j c
      · exact ⟨d,fun eq => hj (h.symm.trans eq)⟩
      · exact ⟨c,h⟩
    obtain ⟨z,hz⟩ := pick
    by_cases az : D.memory i a = D.memory i z
    · exact ⟨b,z,fun eq => hi (az.trans eq.symm), fun eq => hz (ab.trans eq)⟩
    · exact ⟨a,z,az,hz⟩
  · exact ⟨a,b,hi,ab⟩

/-- For n ≥ 2, only stacks on n−1 trials need be tested.
For a proper blocked set omit an outside site. If the entire set is
blocked, choose a single pair changing two memory coordinates. -/
theorem deletion_test (single : D.Single) (i j : V) (ne : j ≠ i) :
    D.Safe ↔ ∀ x : V, ∀ a b : {v : V // v ≠ x} → H, ¬ D.Collision a b := by
  classical
  constructor
  · exact fun safe _ => safe _
  · intro test
    apply (D.safe_iff single).mpr
    intro K block
    by_cases full : ∀ v, K v
    · let a v := Classical.choose (block.2 v (full v))
      let b v := Classical.choose (Classical.choose_spec (block.2 v (full v)))
      have changes (v : V) : D.memory v (a v) ≠ D.memory v (b v) :=
        (Classical.choose_spec (Classical.choose_spec (block.2 v (full v)))).2
      obtain ⟨p,q,hp,hq⟩ := D.two_changes i j _ _ _ _ (changes i) (changes j)
      let A (v : {v : V // v ≠ i}) := if v.val = j then p else a v
      let B (v : {v : V // v ≠ i}) := if v.val = j then q else b v
      have changed (v : V) : ∃ u, D.memory v (A u) ≠ D.memory v (B u) := by
        by_cases vi : v=i
        · subst v; exact ⟨⟨j,ne⟩,by simpa [A,B] using hp⟩
        by_cases vj : v=j
        · subst v; exact ⟨⟨j,ne⟩,by simpa [A,B] using hq⟩
        · exact ⟨⟨v,vi⟩,by simpa [A,B,vj] using changes v⟩
      apply test i A B
      constructor
      · intro eq
        obtain ⟨u,diff⟩ := changed i
        exact diff (congrArg (D.memory i) (congrFun eq u))
      · exact fun v => (D.local_alternative A B v).mpr (.inr (changed v))
    · have outside : ∃ x, ¬ K x := Classical.byContradiction
        fun no => full fun v => Classical.byContradiction fun h => no ⟨v,h⟩
      obtain ⟨x,hx⟩ := outside
      obtain ⟨k,hk⟩ := block.1
      obtain ⟨a,b,hit⟩ := D.block_collision block
      let r (u : {v : V // v ≠ x}) : Subtype K := if h : K u.val then ⟨u.val,h⟩ else ⟨k,hk⟩
      apply test x _ _ (D.reindex hit r ?_)
      intro t
      exact ⟨⟨t.val,fun eq => hx (eq ▸ t.property)⟩, by simp [r,t.property]⟩
#print axioms local_alternative
#print axioms covered
#print axioms stacked
#print axioms cycle
#print axioms collision_block
#print axioms block_collision
#print axioms safe_iff
#print axioms safe_single
#print axioms ready_smaller
#print axioms serial_unblocked
#print axioms find_ready
#print axioms build_serial
#print axioms safe_serial
#print axioms bounded_test
#print axioms common_control
#print axioms edge_forward
#print axioms reindex
#print axioms two_changes
#print axioms deletion_test
end Model
end LocalConflict
