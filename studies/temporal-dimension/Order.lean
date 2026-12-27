import Std

/-!
Order compatibility of arbitrary joint-response witnesses.

An edge (i,S) says that varying laboratory i can alter the joint marginal
on S. Order lists are latest FIRST, so the head is a possible last lab.
Use a finite lab list with each lab once. The combinatorial statements
also work with repetitions. A target list tests only membership when a
set containment is checked. Edges are allowed to depend on the exact
target list. "Proper" means no source belongs to its own target.

The assumptions not derived here include a choice of laboratories and
which settings count as variations of the same experiment.
-/
namespace ResponseOrder
variable {V : Type}

abbrev Edge (V : Type) := V → List V → Prop

def Proper (E : Edge V) := ∀ i S, E i S → i ∉ S

/-- An admissible last lab in remaining set K. -/
def Sink (E : Edge V) (K : List V) (i : V) : Prop :=
  ∀ S, E i S → S ⊆ K → False

/-- A complete sequence of admissible choices. -/
def Legal (E : Edge V) : List V → Prop
  | [] => True
  | i :: w => Sink E (i :: w) i ∧ Legal E w

/-- Whenever i→S occurs, at least one target must be later than i.
Edges extending outside this particular word are irrelevant. -/
def WitnessOrder (E : Edge V) (w : List V) : Prop :=
  ∀ p i t, w = p ++ i :: t → ∀ S, E i S → S ⊆ w → ∃ j, j ∈ S ∧ j ∈ p

/-- No source among the late labs affects a marginal on the early labs. -/
def Cuts (E : Edge V) (w : List V) : Prop :=
  ∀ late early, w = late ++ early →
    ∀ i ∈ late, ∀ S, S ⊆ early → ¬ E i S

def Feasible (E : Edge V) (labs : List V) : Prop :=
  ∃ w, labs.Perm w ∧ Legal E w

def Blocked (E : Edge V) (K : List V) : Prop :=
  K ≠ [] ∧ ∀ i ∈ K, ¬ Sink E K i

/-- "Subset" is by membership. Quantifying over duplicate lists does
not change the statement. -/
def EverySubset (E : Edge V) (labs : List V) : Prop :=
  ∀ K, K ⊆ labs → K ≠ [] → ∃ i, i ∈ K ∧ Sink E K i

variable {E : Edge V} {K L w : List V} {i : V}

theorem sink_restrict (h : Sink E L i) (sub : K ⊆ L) :
    Sink E K i := fun S he hs => h S he (hs.trans sub)

theorem legal_tail (p : List V) (h : Legal E (p ++ w)) : Legal E w := by
  induction p with
  | nil => exact h
  | cons a p ih =>
    rw [List.cons_append, Legal] at h
    exact ih h.2

theorem legal_iff_witness (nd : w.Nodup) : Legal E w ↔ WitnessOrder E w := by
  constructor
  · intro hw p i t eq S he hs
    subst w
    have ht := legal_tail p hw
    rw [Legal] at ht
    apply Classical.byContradiction
    intro hn
    apply ht.1 S he
    intro j hj
    exact (List.mem_append.mp (hs hj)).resolve_left (fun hp => hn ⟨j,hj,hp⟩)
  · intro h
    induction w with
    | nil => trivial
    | cons i t ih =>
      rw [Legal]
      constructor
      · intro S he hs
        obtain ⟨j,_,hj⟩ := h [] i t rfl S he hs
        exact List.not_mem_nil hj
      · apply ih (List.nodup_cons.mp nd).2
        intro p j y eq S he hs
        obtain ⟨k,hk,hp⟩ := h (i::p) j y (by simp [eq]) S he
          (List.subset_cons_of_subset i hs)
        exact ⟨k,hk,(List.mem_cons.mp hp).resolve_left
          (fun hki => (List.nodup_cons.mp nd).1 (hki ▸ hs hk))⟩

theorem legal_iff_cuts (proper : Proper E) : Legal E w ↔ Cuts E w := by
  induction w with
  | nil =>
    simp [Legal, Cuts]
  | cons i t ih =>
    rw [Legal, ih]
    constructor
    · rintro ⟨hi,ht⟩ late early he j hj S hs hjS
      cases late with
      | nil => exact List.not_mem_nil hj
      | cons k p =>
        rw [List.cons_append] at he
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        rcases List.mem_cons.mp hj with rfl | h
        · exact hi S hjS (hs.trans
            (List.subset_cons_of_subset _ (List.subset_append_right p early)))
        · exact ht p early rfl j h S hs hjS
    · intro h
      constructor
      · intro S he hs
        apply h [i] t rfl i (by simp) S _ he
        intro j hj
        exact (List.mem_cons.mp (hs hj)).resolve_left
          (fun eq => proper i S he (eq ▸ hj))
      · intro p early eq j hj S hs he
        exact h (i::p) early (by simp [eq]) j (List.mem_cons_of_mem i hj) S hs he

theorem subset_pass (h : EverySubset E L) (sub : K ⊆ L) :
    EverySubset E K := fun t ht => h t (ht.trans sub)

theorem legal_pass (h : Legal E w) : EverySubset E w := by
  induction w with
  | nil =>
    intro K hs hn
    exact False.elim (hn (List.eq_nil_iff_forall_not_mem.mpr
      (fun _ hm => List.not_mem_nil (hs hm))))
  | cons i t ih =>
    rw [Legal] at h
    intro K hs hn
    by_cases hi : i ∈ K
    · exact ⟨i,hi,sink_restrict h.1 hs⟩
    · apply ih h.2 K _ hn
      intro j hj
      exact (List.mem_cons.mp (hs hj)).resolve_left (fun eq => hi (eq ▸ hj))

theorem pass_feasible (h : EverySubset E L) : Feasible E L := by
  classical
  suffices hc : ∀ n : Nat, ∀ t : List V, t.length ≤ n →
      EverySubset E t → Feasible E t from hc L.length L (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro t hlen _
    have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst t
    exact ⟨[],List.Perm.refl _, trivial⟩
  | succ n ih =>
    intro t hlen ht
    by_cases hn : t = []
    · subst t
      exact ⟨[],List.Perm.refl _,trivial⟩
    obtain ⟨i,hi,s⟩ := ht t (List.Subset.refl _) hn
    obtain ⟨u,p,hu⟩ := ih (t.erase i)
      (by rw [List.length_erase_of_mem hi]; omega)
      (subset_pass ht List.erase_subset)
    have perm := (List.perm_cons_erase hi).trans (p.cons i)
    exact ⟨i::u,perm,by rw [Legal]; exact ⟨sink_restrict s perm.symm.subset,hu⟩⟩

theorem feasible_iff : Feasible E L ↔ EverySubset E L := by
  constructor
  · rintro ⟨w,p,h⟩
    exact subset_pass (legal_pass h) p.subset
  · exact pass_feasible

theorem obstruction : ¬ Feasible E L ↔ ∃ K, K ⊆ L ∧ Blocked E K := by
  rw [feasible_iff]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro K hs hk
    apply Classical.byContradiction
    intro none
    exact hn ⟨K,hs,hk,fun i hi si => none ⟨i,hi,si⟩⟩
  · rintro ⟨K,hs,hn,hblock⟩ pass
    obtain ⟨i,hi,si⟩ := pass K hs hn
    exact hblock i hi si

theorem greedy_step (h : Feasible E L) (hi : i ∈ L) (s : Sink E L i) :
    ∃ t, L.Perm (i::t) ∧ Legal E (i::t) := by
  classical
  obtain ⟨u,p,hu⟩ := pass_feasible (subset_pass (feasible_iff.mp h)
    (List.erase_subset (l := L) (a := i)))
  have perm := (List.perm_cons_erase hi).trans (p.cons i)
  exact ⟨u,perm,by rw [Legal]; exact ⟨sink_restrict s perm.symm.subset,hu⟩⟩

/-- Exactly one admissible choice at every stage of this sequence. -/
def Rigid (E : Edge V) : List V → Prop
  | [] => True
  | i::t => (∀ j ∈ i::t, Sink E (i::t) j → j=i) ∧ Rigid E t

theorem unique_order (h : Legal E w) :
    Rigid E w ↔ ∀ t, w.Perm t → Legal E t → t=w := by
  induction w with
  | nil =>
    constructor
    · exact fun _ _ p _ => p.symm.eq_nil
    · exact fun _ => trivial
  | cons i t ih =>
    rw [Legal] at h
    rw [Rigid,ih h.2]
    constructor
    · rintro ⟨one,tail⟩ u p hu
      cases u with
      | nil => exact False.elim (List.cons_ne_nil _ _ p.eq_nil)
      | cons j v =>
        rw [Legal] at hu
        have eq := one j (p.symm.subset (by simp)) (sink_restrict hu.1 p.subset)
        subst j
        rw [tail v ((List.perm_cons _).mp p) hu.2]
    · intro uniq
      constructor
      · intro j hj sj
        have feasible : Feasible E (i::t) := ⟨_, List.Perm.refl _,by rw [Legal]; exact h⟩
        obtain ⟨y,p,hy⟩ := greedy_step feasible hj sj
        exact (List.cons.inj (uniq _ p hy)).1
      · intro u p hu
        exact (List.cons.inj (uniq _ (p.cons i)
          (by rw [Legal]; exact ⟨sink_restrict h.1 (p.cons i).symm.subset,hu⟩))).2

/-- u is earlier than v in chronological order. -/
def Before (w : List V) (u v : V) :=
  ∃ late early, w=late++early ∧ v ∈ late ∧ u ∈ early

/-- Additional edge v → {u}. This tests the feasibility of the reverse. -/
def Opposite (E : Edge V) (u v : V) : Edge V :=
  fun i S => E i S ∨ (i=v ∧ S=[u])

def Forced (E : Edge V) (L : List V) (u v : V) :=
  ∀ w, L.Perm w → Legal E w → Before w u v

variable {u v : V}

theorem opposite_proper (h : Proper E) (ne : u ≠ v) : Proper (Opposite E u v) := by
  intro i S he
  rcases he with edge | ⟨rfl,rfl⟩
  · exact h i S edge
  · exact fun hv => ne (List.mem_singleton.mp hv).symm

theorem opposite_legal (h : Proper E) (ne : u ≠ v) :
    Legal (Opposite E u v) w ↔ Legal E w ∧ ¬ Before w u v := by
  rw [legal_iff_cuts (opposite_proper h ne),legal_iff_cuts h]
  constructor
  · intro hc
    constructor
    · intro l r eq i hi S hs he
      exact hc l r eq i hi S hs (.inl he)
    · rintro ⟨l,r,eq,hv,hu⟩
      exact hc l r eq v hv [u] (by simp [List.cons_subset,hu]) (.inr ⟨rfl,rfl⟩)
  · rintro ⟨hc,hn⟩ l r eq i hi S hs he
    rcases he with edge | ⟨rfl,rfl⟩
    · exact hc l r eq i hi S hs edge
    · exact hn ⟨l,r,eq,hi,hs (by simp)⟩

theorem force_obstruction (h : Proper E) (ne : u ≠ v) :
    Forced E L u v ↔ ¬Feasible (Opposite E u v) L := by
  constructor
  · rintro force ⟨w,p,hw⟩
    obtain ⟨good,hn⟩ := (opposite_legal h ne).mp hw
    exact hn (force w p good)
  · intro hn w p hw
    apply Classical.byContradiction
    exact fun bad => hn ⟨w,p,(opposite_legal h ne).mpr ⟨hw,bad⟩⟩

/-- Exact forced-pair certificate, requiring no enumeration of orders.
In some live subset containing both, only v can be last. -/
theorem forced_pair (h : Proper E) (ok : Feasible E L) (ne : u ≠ v) :
    Forced E L u v ↔ ∃ T, T ⊆ L ∧ u ∈ T ∧ v ∈ T ∧
      ∀ j ∈ T, j ≠ v → ¬ Sink E T j := by
  rw [force_obstruction h ne,obstruction]
  constructor
  · rintro ⟨T,sub,hn,block⟩
    obtain ⟨k,hk,sk⟩ := feasible_iff.mp ok T sub hn
    have hov : k=v ∧ u ∈ T := by
      apply Classical.byContradiction
      intro no
      apply block k hk
      intro S he hs
      rcases he with edge | ⟨eq,rfl⟩
      · exact sk S edge hs
      · exact no ⟨eq,hs (by simp)⟩
    refine ⟨T,sub,hov.2,hov.1 ▸ hk,?_⟩
    intro j hj nj sj
    apply block j hj
    intro S he hs
    exact sj S (he.resolve_right (fun x => nj x.1)) hs
  · rintro ⟨T,sub,hu,hv,other⟩
    refine ⟨T,sub,?_,?_⟩
    · intro nil
      subst T; exact List.not_mem_nil hu
    · intro j hj sj
      by_cases eq : j=v
      · exact sj [u] (.inr ⟨eq,rfl⟩) (by simp [List.cons_subset,hu])
      · exact other j hj eq (fun S he hs => sj S (.inl he) hs)

section Marginals
/-!
M S x is a joint marginal at the (product) input setting x. Its value
may have any type depending on S, e.g. a function from output strings
on S to probabilities. Consistency of marginals is required only in
the direction from prefix laws to smaller marginal laws.
-/
variable {X : V → Type} {Y : List V → Type}
abbrev Input (X : V → Type) := (i : V) → X i
abbrev Marginals (X : V → Type) (Y : List V → Type) :=
  (S : List V) → Input X → Y S

def Consistent (M : Marginals X Y) :=
  ∀ S T, S ⊆ T → ∀ x y, M T x = M T y → M S x = M S y

def Effect (M : Marginals X Y) : Edge V := fun i S =>
  i ∉ S ∧ ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ M S x ≠ M S y

def Prefix (M : Marginals X Y) (word : List V) :=
  ∀ late early, word=late++early → ∀ x y,
    (∀ i, i ∉ late → x i = y i) → M early x = M early y

variable {M : Marginals X Y}

theorem effect_proper (M : Marginals X Y) : Proper (Effect M) :=
  fun _ _ he => he.1

/-- Independence from each single-site variation implies independence
from changing the entire block, by a path through the Cartesian inputs. -/
theorem change_block {late S : List V} (clear : ∀ i ∈ late, ¬ Effect M i S)
    (separate : ∀ i ∈ late, i ∉ S) (x y : Input X)
    (h : ∀ i, i ∉ late → x i=y i) : M S x = M S y := by
  classical
  induction late generalizing x with
  | nil =>
    have he : x=y := funext fun i => h i (by simp)
    rw [he]
  | cons i late ih =>
    let z : Input X := fun j => if j=i then y j else x j
    have first : M S x = M S z := by
      apply Classical.byContradiction
      intro hc
      exact clear i (by simp)
        ⟨separate i (by simp), x,z,fun j hj => by simp [z,hj],hc⟩
    refine first.trans (ih (fun j hj => clear j (List.mem_cons_of_mem i hj))
      (fun j hj => separate j (List.mem_cons_of_mem i hj)) z ?_)
    intro j hj
    by_cases hji : j=i
    · simp [z,hji]
    · simpa [z,hji] using h j (by simp [hj,hji])

theorem prefix_iff (cons : Consistent M) (nd : w.Nodup) :
    Prefix M w ↔ Legal (Effect M) w := by
  rw [legal_iff_cuts (effect_proper M)]
  constructor
  · rintro pass late early eq i hi S hs ⟨_,x,y,hxy,hne⟩
    apply hne
    apply cons S early hs x y
    apply pass late early eq x y
    intro j hj
    exact hxy j fun eqji => hj (eqji.symm ▸ hi)
  · intro cut late early eq x y h
    apply change_block (late := late) _ _ x y h
    · exact fun j hj => cut late early eq j hj _ (List.Subset.refl _)
    · intro j hj hj'
      subst w
      exact (List.nodup_append.mp nd).2.2 j hj j hj' rfl

theorem prefix_order_iff (cons : Consistent M) (nd : w.Nodup) :
    Prefix M w ↔ WitnessOrder (Effect M) w :=
  (prefix_iff cons nd).trans (legal_iff_witness nd)

theorem prefix_obstruction (cons : Consistent M) (nd : L.Nodup) :
    (¬ ∃ t, L.Perm t ∧ Prefix M t) ↔
      ∃ T, T ⊆ L ∧ Blocked (Effect M) T := by
  rw [← obstruction]
  apply not_congr
  constructor
  · rintro ⟨t,p,ht⟩
    exact ⟨t,p,(prefix_iff cons (p.nodup_iff.mp nd)).mp ht⟩
  · rintro ⟨t,p,ht⟩
    exact ⟨t,p,(prefix_iff cons (p.nodup_iff.mp nd)).mpr ht⟩

end Marginals

section Threshold
/-!
The comparison does not assume subadditivity, monotonicity in the
target, or even a linear order on scores. With finitely many subsets,
ordinary real scores, and canonical (or permutation-invariant) subset
representatives, the threshold statement gives a min-max equality.
-/
variable {R : Type} [LE R]
abbrev Score (V R : Type) := V → List V → R

def Above (score : Score V R) (τ : R) : Edge V :=
  fun i S => i ∉ S ∧ ¬ score i S ≤ τ

def Bound (score : Score V R) (τ : R) (L : List V) (i : V) :=
  ∀ S, i ∉ S → S ⊆ L → score i S ≤ τ

def Fits (score : Score V R) (τ : R) (w : List V) :=
  ∀ p i t, w=p ++ i::t → Bound score τ (i::t) i

variable {score : Score V R} {τ : R}

theorem above_proper (score : Score V R) (τ : R) : Proper (Above score τ) :=
  fun _ _ he => he.1

theorem bound_iff : Bound score τ L i ↔ Sink (Above score τ) L i := by
  constructor
  · exact fun h S he hs => he.2 (h S he.1 hs)
  · intro h S hi hs
    apply Classical.byContradiction
    exact fun hn => h S ⟨hi,hn⟩ hs

theorem fits_iff : Fits score τ w ↔ Legal (Above score τ) w := by
  constructor
  · intro fit
    induction w with
    | nil => trivial
    | cons i t ih =>
      rw [Legal]
      exact ⟨bound_iff.mp (fit [] i t rfl),ih
        (fun p j v eq => fit (i::p) j v (by simp [eq]))⟩
  · intro h p i t eq
    subst w
    have hh := legal_tail p h
    rw [Legal] at hh
    exact bound_iff.mpr hh.1

/-- Bottleneck duality in threshold form. No optimization primitives. -/
theorem minimax :
    (∃ w, L.Perm w ∧ Fits score τ w) ↔
      ∀ T, T ⊆ L → T ≠ [] → ∃ i, i ∈ T ∧ Bound score τ T i := by
  simp only [fits_iff,bound_iff]
  exact feasible_iff

theorem threshold_force (ok : ∃ w, L.Perm w ∧ Fits score τ w) (ne : u ≠ v) :
    (∀ w, L.Perm w → Fits score τ w → Before w u v) ↔
    ∃ T, T ⊆ L ∧ u ∈ T ∧ v ∈ T ∧ ∀ j ∈ T, j ≠ v → ¬ Bound score τ T j := by
  simp only [fits_iff,bound_iff] at ok ⊢
  exact forced_pair (above_proper score τ) ok ne

end Threshold
#print axioms sink_restrict
#print axioms legal_tail
#print axioms legal_iff_witness
#print axioms legal_iff_cuts
#print axioms subset_pass
#print axioms legal_pass
#print axioms pass_feasible
#print axioms feasible_iff
#print axioms obstruction
#print axioms greedy_step
#print axioms unique_order
#print axioms opposite_proper
#print axioms opposite_legal
#print axioms force_obstruction
#print axioms forced_pair
#print axioms effect_proper
#print axioms change_block
#print axioms prefix_iff
#print axioms prefix_order_iff
#print axioms prefix_obstruction
#print axioms above_proper
#print axioms bound_iff
#print axioms fits_iff
#print axioms minimax
#print axioms threshold_force
end ResponseOrder
