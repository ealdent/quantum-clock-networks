import Init

/-!
One fixed root sector, represented by a family S of finite routes. Events
are edge labels, distinct within each route. No order between routes is
assumed. Must concerns every route containing the later event. May concerns
at least one route. These definitions concern route precedence alone.
-/

namespace RouteOrder

universe u
abbrev Routes (E : Type u) := List E → Prop
variable {E : Type u} {a b c : E} {p r : List E} {S : Routes E}

inductive Earlier (a b : E) : List E → Prop where
  | here {t} : b ∈ t → Earlier a b (a :: t)
  | skip {x t} : Earlier a b t → Earlier a b (x :: t)

def Distinct (S : Routes E) : Prop := ∀ p, S p → p.Nodup

def Occurs (S : Routes E) (b : E) : Prop := ∃ p, S p ∧ b ∈ p

def May (S : Routes E) (a b : E) : Prop := ∃ p, S p ∧ Earlier a b p

/-- Requiring b to occur excludes vacuous comparisons with missing events. -/
def Must (S : Routes E) (a b : E) : Prop :=
  Occurs S b ∧ ∀ p, S p → b ∈ p → Earlier a b p

def StrictOrder (R : E → E → Prop) : Prop :=
  (∀ i, ¬ R i i) ∧ (∀ ⦃i j k⦄, R i j → R j k → R i k)

/- Small list facts proved directly from the constructors so the
kernel audit covers this file without logical axioms. -/
private theorem split_unique (d : (a :: p).Nodup) : a ∉ p ∧ p.Nodup :=
  ⟨fun h => (List.pairwise_cons.mp d).1 a h rfl, (List.pairwise_cons.mp d).2⟩

private theorem split_member (h : a ∈ b :: p) : a = b ∨ a ∈ p := by
  cases h with
  | head _ => exact Or.inl rfl
  | tail _ h => exact Or.inr h

private theorem app_one (t : List E) (b : E) (u : List E) :
    (t ++ [b]) ++ u = t ++ (b :: u) := by
  induction t with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

private theorem drop_one (t : List E) (h : a ∈ t ++ [b]) (ne : a ≠ b) :
    a ∈ t := by
  induction t with
  | nil =>
    have bad : a ∈ ([] : List E) := (split_member h).resolve_left ne
    cases bad
  | cons _ _ ih =>
    rcases split_member h with e | left
    · subst a
      exact .head _
    · exact .tail _ (ih left)

theorem earlier_mem (ab : Earlier a b p) : a ∈ p ∧ b ∈ p := by
  induction ab with
  | here h => exact ⟨.head _, .tail _ h⟩
  | skip _ ih => exact ⟨.tail _ ih.1, .tail _ ih.2⟩

theorem earlier_ne (d : p.Nodup) (ab : Earlier a b p) : a ≠ b := by
  induction ab with
  | here h =>
    intro e
    subst b
    exact (split_unique d).1 h
  | skip _ ih => exact ih (split_unique d).2

theorem earlier_trans (d : p.Nodup) (ab : Earlier a b p)
    (bc : Earlier b c p) : Earlier a c p := by
  induction p with
  | nil => cases ab
  | cons x t ih =>
    obtain ⟨absent, nd⟩ := split_unique d
    cases ab with
    | here h =>
      cases bc with
      | here _ => exact False.elim (absent h)
      | skip h' => exact .here (earlier_mem h').2
    | skip h =>
      cases bc with
      | here _ => exact False.elim (absent (earlier_mem h).2)
      | skip h' => exact .skip (ih nd h h')

theorem must_may (ab : Must S a b) : May S a b := by
  obtain ⟨q, s, m⟩ := ab.1
  exact ⟨q, s, ab.2 q s m⟩

theorem may_ne (d : Distinct S) (ab : May S a b) : a ≠ b := by
  obtain ⟨q, s, h⟩ := ab
  exact earlier_ne (d q s) h

theorem must_trans (d : Distinct S) (ab : Must S a b)
    (bc : Must S b c) : Must S a c := by
  refine ⟨bc.1, ?_⟩
  intro q s m
  have h := bc.2 q s m
  exact earlier_trans (d q s) (ab.2 q s (earlier_mem h).1) h

theorem must_strict (d : Distinct S) : StrictOrder (Must S) :=
  ⟨fun _ h => may_ne d (must_may h) rfl, fun _ _ _ => must_trans d⟩

/-! Recovery from support of all prefixes, with the order within each
prefix erased. This test cannot be applied to terminal sets alone. -/

def Record (S : Routes E) (X : E → Prop) : Prop :=
  ∃ t u, S (t ++ u) ∧ ∀ i, X i ↔ i ∈ t

def ImpliesMark (S : Routes E) (a b : E) : Prop :=
  ∀ X, Record S X → X b → X a

theorem prefix_mem {t u : List E} (d : (t ++ u).Nodup)
    (ab : Earlier a b (t ++ u)) (m : b ∈ t) : a ∈ t := by
  induction t with
  | nil => cases m
  | cons x t ih =>
    obtain ⟨absent, nd⟩ := split_unique d
    cases ab with
    | here _ => exact .head _
    | skip h =>
      rcases split_member m with e | m'
      · subst b
        exact False.elim (absent (earlier_mem h).2)
      · exact .tail _ (ih nd h m')

theorem earlier_of_left {t u : List E} (m : a ∈ t) :
    Earlier a b (t ++ b :: u) := by
  induction t with
  | nil => cases m
  | cons x t ih =>
    rcases split_member m with e | m'
    · subst x
      exact .here (List.mem_append_right t (.head _))
    · exact .skip (ih m')

theorem must_iff_record (d : Distinct S) :
    Must S a b ↔ Occurs S b ∧ a ≠ b ∧ ImpliesMark S a b := by
  constructor
  · intro h
    refine ⟨h.1, may_ne d (must_may h), ?_⟩
    rintro X ⟨t, u, s, eq⟩ xb
    have m := (eq b).mp xb
    exact (eq a).mpr (prefix_mem (d _ s) (h.2 _ s (List.mem_append_left u m)) m)
  · rintro ⟨occ, ne, impl⟩
    refine ⟨occ, ?_⟩
    intro q s m
    obtain ⟨t, u, rfl⟩ := List.append_of_mem m
    have recd : Record S (fun i => i ∈ t ++ [b]) := by
      refine ⟨t ++ [b], u, ?_, fun _ => Iff.rfl⟩
      rw [app_one]
      exact s
    have mem := impl _ recd (List.mem_append_right t (.head _))
    exact earlier_of_left (drop_one t mem ne)

/-! Exactly when a common order respects every route. -/

def Compatible (S : Routes E) (R : E → E → Prop) : Prop :=
  ∀ p, S p → List.Pairwise R p

theorem pairwise_iff {R : E → E → Prop} :
    List.Pairwise R p ↔ ∀ i j, Earlier i j p → R i j := by
  constructor
  · intro pair i j h
    induction h with
    | here mem => exact (List.pairwise_cons.mp pair).1 _ mem
    | skip _ ih => exact ih (List.pairwise_cons.mp pair).2
  · intro h
    induction p with
    | nil => exact .nil
    | cons x t ih =>
      exact .cons (fun y mem => h x y (.here mem)) (ih fun i j ij => h i j (.skip ij))

/-- In particular, a proposed linear extension works exactly when it
contains every May pair. Acyclicity is then necessary. -/
theorem compatible_iff {R : E → E → Prop} :
    Compatible S R ↔ ∀ i j, May S i j → R i j := by
  constructor
  · rintro h i j ⟨q, s, ij⟩
    exact pairwise_iff.mp (h q s) i j ij
  · intro h q s
    exact pairwise_iff.mpr fun i j ij => h i j ⟨q, s, ij⟩

inductive Reach (S : Routes E) : E → E → Prop where
  | edge {i j} : May S i j → Reach S i j
  | chain {i j k} : Reach S i j → Reach S j k → Reach S i k

def Acyclic (S : Routes E) : Prop := ∀ i, ¬ Reach S i i

theorem least_common_order {R : E → E → Prop} (o : StrictOrder R)
    (h : Compatible S R) (path : Reach S a b) : R a b := by
  induction path with
  | edge e => exact compatible_iff.mp h _ _ e
  | chain _ _ ih₁ ih₂ => exact o.2 ih₁ ih₂

theorem acyclic_iff :
    Acyclic S ↔ ∃ R, StrictOrder R ∧ Compatible S R := by
  constructor
  · intro h
    exact ⟨Reach S, ⟨h, fun _ _ _ => Reach.chain⟩,
      compatible_iff.mpr fun _ _ => Reach.edge⟩
  · rintro ⟨R, o, h⟩ i loop
    exact o.1 i (least_common_order o h loop)

/-!
Two routes on one undirected graph, from the same root to the same goal.
Edge 0 joins root to L, 3 joins root to R, 1 joins L to M,
2 joins M to R, 4 joins L to goal, and 5 joins R to goal.
The following checks concern the two listed edge sequences.
-/
def Crossed : Routes Nat := fun q =>
  q = [0, 1, 2, 5] ∨ q = [3, 2, 1, 4]

theorem crossed_distinct : Distinct Crossed := by
  rintro _ (rfl | rfl) <;> decide

theorem crossed_may : May Crossed 1 2 ∧ May Crossed 2 1 :=
  ⟨⟨[0, 1, 2, 5], Or.inl rfl, .skip (.here (.head _))⟩,
   ⟨[3, 2, 1, 4], Or.inr rfl, .skip (.here (.head _))⟩⟩

theorem crossed_cycle : ¬ Acyclic Crossed :=
  fun h => h 1 (.chain (.edge crossed_may.1) (.edge crossed_may.2))

private theorem missing_pair (i j k : E) (ij : i ≠ j) (ik : i ≠ k) : i ∉ [j, k] := by
  intro h
  have bad := (split_member ((split_member h).resolve_left ij)).resolve_left ik
  cases bad

theorem crossed_not_must : ¬ Must Crossed 1 2 ∧ ¬ Must Crossed 2 1 := by
  constructor
  · intro h
    have m := (must_iff_record crossed_distinct).mp h
    have recd : Record Crossed (fun i => i ∈ [3, 2]) :=
      ⟨[3, 2], [1, 4], Or.inr rfl, fun _ => Iff.rfl⟩
    exact missing_pair 1 3 2 (by decide) (by decide) (m.2.2 _ recd (.tail _ (.head _)))
  · intro h
    have m := (must_iff_record crossed_distinct).mp h
    have recd : Record Crossed (fun i => i ∈ [0, 1]) :=
      ⟨[0, 1], [2, 5], Or.inl rfl, fun _ => Iff.rfl⟩
    exact missing_pair 2 0 1 (by decide) (by decide) (m.2.2 _ recd (.tail _ (.head _)))

#print axioms earlier_mem
#print axioms earlier_ne
#print axioms earlier_trans
#print axioms must_may
#print axioms may_ne
#print axioms must_trans
#print axioms must_strict
#print axioms prefix_mem
#print axioms earlier_of_left
#print axioms must_iff_record
#print axioms pairwise_iff
#print axioms compatible_iff
#print axioms least_common_order
#print axioms acyclic_iff
#print axioms crossed_distinct
#print axioms crossed_may
#print axioms crossed_cycle
#print axioms crossed_not_must

end RouteOrder
