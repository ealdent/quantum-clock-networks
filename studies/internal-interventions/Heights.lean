import Init

/-!
Finite local heights for an unordered interaction graph.

Zero denotes an unused site. Each positive height is locally checkable.
The support list may contain duplicates and may include unused sites.
Only this list is finite, the vertex type itself need not be.
-/

namespace Heights

universe u
variable {V : Type u}

structure Graph (V : Type u) where
  adj : V → V → Prop
  flip : ∀ {a b}, adj a b → adj b a
  loopless : ∀ a, ¬ adj a a

variable {G : Graph V} {h k : V → Nat} {a b : V}

def Ranked (G : Graph V) (h : V → Nat) : Prop :=
  ∀ ⦃a b⦄, G.adj a b → 0 < h a → 0 < h b → h a ≠ h b

structure Legal (G : Graph V) (h : V → Nat) : Prop where
  ranked : Ranked G h
  prev : ∀ a, 1 < h a → ∃ b, G.adj b a ∧ h b + 1 = h a

def Arc (G : Graph V) (h : V → Nat) (a b : V) : Prop :=
  G.adj a b ∧ 0 < h a ∧ h a < h b

structure Same (G : Graph V) (h k : V → Nat) : Prop where
  active : ∀ a, 0 < h a ↔ 0 < k a
  arcs : ∀ a b, Arc G h a b ↔ Arc G k a b

inductive Reach (R : V → V → Prop) : V → V → Prop
  | single {a b} : R a b → Reach R a b
  | next {a b c} : Reach R a b → R b c → Reach R a c

theorem path_rises (p : Reach (Arc G h) a b) : h a < h b := by
  induction p with
  | single arc => exact arc.2.2
  | next _ arc ih => exact Nat.lt_trans ih arc.2.2

theorem no_cycle : ¬ Reach (Arc G h) a a := fun p => Nat.lt_irrefl _ (path_rises p)

theorem same_symm (s : Same G h k) : Same G k h :=
  ⟨fun x => (s.active x).symm, fun x y => (s.arcs x y).symm⟩

/-- Local predecessor certificates force the least possible rank at every site. -/
theorem least_rank (l : Legal G h) (s : Same G h k) (x : V) : h x ≤ k x := by
  suffices ∀ n y, h y ≤ n → h y ≤ k y from this (h x) x (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro y bnd; omega
  | succ n ih =>
    intro y bnd
    by_cases one : 1 < h y
    · obtain ⟨z, adj, eq⟩ := l.prev y one
      have smaller := ih z (by omega)
      have hz := ((s.arcs z y).mp ⟨adj, by omega, by omega⟩).2.2
      omega
    · have := s.active y
      omega

theorem unique_height (l : Legal G h) (r : Legal G k) (s : Same G h k) : h = k := by
  funext x
  exact Nat.le_antisymm (least_rank l s x) (least_rank r (same_symm s) x)

def Covers (xs : List V) (h : V → Nat) : Prop := ∀ x, 0 < h x → x ∈ xs

/-- Zero is the default maximum, including for an empty neighbourhood. -/
def Peak (P : V → Prop) (h : V → Nat) (m : Nat) : Prop :=
  (∀ x, P x → h x ≤ m) ∧ (0 < m → ∃ x, P x ∧ h x = m)

theorem peak_unique {P : V → Prop} {m n : Nat} (p : Peak P h m) (q : Peak P h n) :
    m = n := by
  apply Nat.le_antisymm
  · by_cases hm : 0 < m
    · obtain ⟨x, px, eq⟩ := p.2 hm
      exact eq ▸ q.1 x px
    · omega
  · by_cases hn : 0 < n
    · obtain ⟨x, px, eq⟩ := q.2 hn
      exact eq ▸ p.1 x px
    · omega

theorem peak_exists {xs : List V} (c : Covers xs h) (P : V → Prop) :
    ∃ m, Peak P h m := by
  suffices ∀ ys : List V, ∃ m, (∀ x, x ∈ ys → P x → h x ≤ m) ∧
      (0 < m → ∃ x, P x ∧ h x = m) by
    obtain ⟨m, upper, hit⟩ := this xs
    refine ⟨m, ?_, hit⟩
    intro x px
    by_cases pos : 0 < h x
    · exact upper x (c x pos) px
    · omega
  intro ys
  induction ys with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons y ys ih =>
    obtain ⟨m, upper, hit⟩ := ih
    by_cases big : P y ∧ m < h y
    · refine ⟨h y, ?_, fun _ => ⟨y, big.1, rfl⟩⟩
      intro x mem px
      rcases List.mem_cons.mp mem with rfl | rest
      · exact Nat.le_refl _
      · exact Nat.le_trans (upper x rest px) (Nat.le_of_lt big.2)
    · refine ⟨m, ?_, hit⟩
      intro x mem px
      rcases List.mem_cons.mp mem with rfl | rest
      · exact Nat.le_of_not_lt fun bad => big ⟨px, bad⟩
      · exact upper x rest px

section Insertion
variable [DecidableEq V]

def put (h : V → Nat) (a : V) (i : Nat) : V → Nat :=
  fun x => if x = a then i else h x

@[simp]
theorem put_here (h : V → Nat) (a : V) (i : Nat) : put h a i a = i := by
  simp [put]

theorem put_away {x : V} (ne : x ≠ a) (h : V → Nat) (i : Nat) :
    put h a i x = h x := by
  simp [put, ne]

theorem put_back (h : V → Nat) (a : V) : put (put h a 0) a (h a) = h := by
  funext x
  by_cases ne : x = a <;> simp [put, ne]

omit [DecidableEq V] in
theorem neighbours_unequal (ab : G.adj a b) : a ≠ b := by
  intro e
  subst b
  exact G.loopless a ab


theorem drop_ranked (r : Ranked G h) (a : V) : Ranked G (put h a 0) := by
  intro x y adj hx hy
  by_cases xa : x = a
  · simp [xa] at hx
  by_cases ya : y = a
  · simp [ya] at hy
  simp only [put_away xa, put_away ya] at hx hy ⊢
  exact r adj hx hy

/-- The inverse operation is local. A sink sees no higher adjacent site. -/
def Sink (G : Graph V) (h : V → Nat) (a : V) : Prop :=
  0 < h a ∧ ∀ b, G.adj b a → h b < h a

theorem drop_legal (l : Legal G h) (s : Sink G h a) : Legal G (put h a 0) := by
  refine ⟨drop_ranked l.ranked a, ?_⟩
  intro x large
  by_cases xa : x = a
  · simp [xa] at large
  rw [put_away xa] at large ⊢
  obtain ⟨y, adj, eq⟩ := l.prev x large
  have ya : y ≠ a := by
    intro ya
    subst y
    have := s.2 x (G.flip adj)
    omega
  exact ⟨y, adj, by rw [put_away ya, eq]⟩

theorem add_legal {m : Nat} (l : Legal G h) (unused : h a = 0)
    (p : Peak (fun b => G.adj b a) h m) : Legal G (put h a (m+1)) := by
  constructor
  · intro x y adj hx hy
    by_cases xa : x = a
    · subst x
      have := p.1 y (G.flip adj)
      rw [put_here, put_away (neighbours_unequal (G.flip adj))]
      omega
    by_cases ya : y = a
    · subst y
      have := p.1 x adj
      rw [put_here, put_away xa]
      omega
    simp only [put_away xa, put_away ya] at hx hy ⊢
    exact l.ranked adj hx hy
  · intro x large
    by_cases xa : x = a
    · subst x
      rw [put_here] at large ⊢
      obtain ⟨y, adj, eq⟩ := p.2 (by omega)
      exact ⟨y, adj, by rw [put_away (neighbours_unequal adj), eq]⟩
    rw [put_away xa] at large ⊢
    obtain ⟨y, adj, eq⟩ := l.prev x large
    have ya : y ≠ a := by intro ya; subst y; omega
    exact ⟨y, adj, by rw [put_away ya, eq]⟩

theorem add_sink {m : Nat} (p : Peak (fun b => G.adj b a) h m) :
    Sink G (put h a (m+1)) a := by
  refine ⟨by simp, ?_⟩
  intro b adj
  rw [put_here, put_away (neighbours_unequal adj)]
  exact Nat.lt_succ_of_le (p.1 b adj)

theorem drop_peak (l : Legal G h) (s : Sink G h a) :
    Peak (fun b => G.adj b a) (put h a 0) (h a - 1) := by
  constructor
  · intro x adj
    have := s.2 x adj
    rw [put_away (neighbours_unequal adj)]
    omega
  · intro large
    obtain ⟨x, adj, eq⟩ := l.prev a (by omega)
    exact ⟨x, adj, by rw [put_away (neighbours_unequal adj)]; omega⟩

theorem sink_reversible (l : Legal G h) :
    Sink G h a ↔ ∃ m, Peak (fun b => G.adj b a) (put h a 0) m ∧
      put (put h a 0) a (m+1) = h := by
  constructor
  · intro s
    refine ⟨h a - 1, drop_peak l s, ?_⟩
    have pos := s.1
    rw [show h a - 1 + 1 = h a by omega, put_back]
  · rintro ⟨m, p, eq⟩
    exact eq ▸ add_sink p

/-- Every step can use any unused site, and its local new value is unique. -/
theorem can_add {xs : List V} (c : Covers xs h) (l : Legal G h) (unused : h a = 0) :
    ∃ m, Peak (fun b => G.adj b a) h m ∧ Legal G (put h a (m+1)) ∧
      Sink G (put h a (m+1)) a ∧ ∀ n, Peak (fun b => G.adj b a) h n → n = m := by
  obtain ⟨m, p⟩ := peak_exists c (fun b => G.adj b a)
  exact ⟨m, p, add_legal l unused p, add_sink p, fun _ q => peak_unique q p⟩

inductive Built (G : Graph V) : (V → Nat) → Prop
  | empty : Built G (fun _ => 0)
  | step {h : V → Nat} {a : V} {m : Nat} :
      Built G h → h a = 0 → Peak (fun b => G.adj b a) h m → Built G (put h a (m+1))

theorem built_legal (bld : Built G h) : Legal G h := by
  induction bld with
  | empty =>
    constructor
    · intro _ _ _ bad; simp at bad
    · intro _ bad; omega
  | step _ unused p ih => exact add_legal ih unused p


theorem reinstate {m : Nat} (hs : Sink G h a) (s : Same G (put h a 0) k)
    (p : Peak (fun b => G.adj b a) k m) : Same G h (put k a (m+1)) := by
  have ht := add_sink p
  have act : ∀ x, 0 < h x ↔ 0 < put k a (m+1) x := by
    intro x
    by_cases xa : x = a
    · subst x
      exact iff_of_true hs.1 ht.1
    · have eq := s.active x
      rw [put_away xa] at eq ⊢
      exact eq
  refine ⟨act, ?_⟩
  intro x y
  by_cases xa : x = a
  · subst x
    constructor
    · intro arc
      exact False.elim (Nat.lt_asymm arc.2.2 (hs.2 y (G.flip arc.1)))
    · intro arc
      exact False.elim (Nat.lt_asymm arc.2.2 (ht.2 y (G.flip arc.1)))
  by_cases ya : y = a
  · subst y
    constructor
    · intro arc
      exact ⟨arc.1, (act x).mp arc.2.1, ht.2 x arc.1⟩
    · intro arc
      exact ⟨arc.1, (act x).mpr arc.2.1, hs.2 x arc.1⟩
  · have eq := s.arcs x y
    simp only [Arc, put_away xa, put_away ya] at eq ⊢
    exact eq

theorem smaller_cover {xs : List V} (c : Covers xs h) (pos : 0 < h a) :
    Covers (xs.erase a) (put h a 0) ∧ (xs.erase a).length < xs.length := by
  constructor
  · intro x active
    by_cases xa : x = a
    · simp [xa] at active
    · rw [put_away xa] at active
      exact (List.mem_erase_of_ne xa).mpr (c x active)
  · have mem := c a pos
    rw [List.length_erase_of_mem mem]
    have := List.length_pos_of_mem mem
    omega

omit [DecidableEq V] in
theorem maximal_sink {xs : List V} (c : Covers xs h) (r : Ranked G h)
    (nonempty : ∃ x, 0 < h x) : ∃ a, Sink G h a := by
  obtain ⟨m, upper, hit⟩ := peak_exists c (fun _ => True)
  obtain ⟨x, pos⟩ := nonempty
  have mp := Nat.lt_of_lt_of_le pos (upper x trivial)
  obtain ⟨a, _, eq⟩ := hit mp
  have ap : 0 < h a := by omega
  refine ⟨a, ap, ?_⟩
  intro b adj
  have := upper b trivial
  by_cases bp : 0 < h b
  · have := r adj bp ap
    omega
  · omega

/-- Any finite ranking of an active subgraph, possibly with gaps, has a
    representative built solely by local additions. It fits in the support size. -/
theorem normalize {xs : List V} (c : Covers xs h) (r : Ranked G h) :
    ∃ k, Built G k ∧ Same G h k ∧ ∀ x, k x ≤ xs.length := by
  suffices ∀ n (ys : List V) (f : V → Nat), ys.length ≤ n → Covers ys f → Ranked G f →
      ∃ k, Built G k ∧ Same G f k ∧ ∀ x, k x ≤ ys.length from
    this xs.length xs h (Nat.le_refl _) c r
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys f bnd cov ranked
    by_cases nonempty : ∃ x, 0 < f x
    · obtain ⟨a, snk⟩ := maximal_sink cov ranked nonempty
      obtain ⟨short, decrease⟩ := smaller_cover cov snk.1
      obtain ⟨k, built, eq, lim⟩ := ih (ys.erase a).length (by omega)
        (ys.erase a) (put f a 0) (Nat.le_refl _) short (drop_ranked ranked a)
      have covk : Covers (ys.erase a) k := fun x pos => short x ((eq.active x).mpr pos)
      have unused : k a = 0 := by
        have := eq.active a
        simp at this
        exact this
      obtain ⟨m, p⟩ := peak_exists covk (fun b => G.adj b a)
      refine ⟨put k a (m+1), Built.step built unused p, reinstate snk eq p, ?_⟩
      intro x
      by_cases xa : x = a
      · subst x
        rw [put_here]
        by_cases mp : 0 < m
        · obtain ⟨y, _, hit⟩ := p.2 mp
          have := lim y
          omega
        · omega
      · rw [put_away xa]
        exact Nat.le_trans (lim x) (Nat.le_of_lt decrease)
    · have zero : f = fun _ => 0 := by
        funext x
        have : ¬ 0 < f x := fun bad => nonempty ⟨x, bad⟩
        exact Nat.eq_zero_of_not_pos this
      rw [zero]
      exact ⟨_, Built.empty, ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩, fun _ => Nat.zero_le _⟩

theorem legal_iff_built {xs : List V} (c : Covers xs h) :
    Legal G h ↔ Built G h := by
  refine ⟨?_, built_legal⟩
  intro l
  obtain ⟨k, built, eq, _⟩ := normalize c l.ranked
  rw [unique_height l (built_legal built) eq]
  exact built

theorem finite_bound {xs : List V} (c : Covers xs h) (l : Legal G h) (x : V) :
    h x ≤ xs.length := by
  obtain ⟨k, built, eq, lim⟩ := normalize c l.ranked
  rw [unique_height l (built_legal built) eq]
  exact lim x


end Insertion

/-! Every acyclic orientation of any finite induced subgraph is attained. -/

def Orients (G : Graph V) (P : V → Prop) (R : V → V → Prop) : Prop :=
  ∀ a b, (R a b ∨ R b a) ↔ G.adj a b ∧ P a ∧ P b

def Acyclic (R : V → V → Prop) : Prop := ∀ a, ¬ Reach R a a

structure Represents (G : Graph V) (P : V → Prop) (R : V → V → Prop) (h : V → Nat) :
    Prop where
  legal : Legal G h
  active : ∀ a, 0 < h a ↔ P a
  arcs : Arc G h = R

variable {P : V → Prop} {R : V → V → Prop} {xs : List V}

theorem represented_unique (u : Represents G P R h) (v : Represents G P R k) :
    h = k := by
  apply unique_height u.legal v.legal
  refine ⟨fun a => (u.active a).trans (v.active a).symm, ?_⟩
  intro a b
  rw [u.arcs, v.arcs]

theorem represented_acyclic (u : Represents G P R h) : Acyclic R := by
  rw [← u.arcs]
  exact fun _ => no_cycle

theorem represented_orientation (u : Represents G P R h) : Orients G P R := by
  rw [← u.arcs]
  intro a b
  rw [← u.active a, ← u.active b]
  constructor
  · rintro (⟨ab, pa, lt⟩ | ⟨ba, pb, lt⟩)
    · exact ⟨ab, pa, Nat.lt_trans pa lt⟩
    · exact ⟨G.flip ba, Nat.lt_trans pb lt, pb⟩
  · rintro ⟨ab, pa, pb⟩
    have ne := u.legal.ranked ab pa pb
    by_cases lt : h a < h b
    · exact .inl ⟨ab, pa, lt⟩
    · exact .inr ⟨G.flip ab, pb, by omega⟩

open Classical

/-- A provisional rank by size of strict predecessor set. Multiplicities
    in the support list do not invalidate strict increase. -/
noncomputable def preds (R : V → V → Prop) (xs : List V) (a : V) :=
  xs.filter (fun x => decide (Reach R x a))

theorem preds_rise (acy : Acyclic R) (ab : R a b) (mem : a ∈ xs) :
    (preds R xs a).length < (preds R xs b).length := by
  have filt : (preds R xs b).filter (fun x => decide (Reach R x a)) = preds R xs a := by
    unfold preds
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases p : Reach R x a
    · simp [p, Reach.next p ab]
    · simp [p]
  rw [← filt]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨a, List.mem_filter.mpr ⟨mem, decide_eq_true (Reach.single ab)⟩,
    fun bad => acy a (of_decide_eq_true bad)⟩

theorem ranked_from_orientation (c : ∀ x, P x → x ∈ xs) (o : Orients G P R)
    (acy : Acyclic R) :
    ∃ f, Ranked G f ∧ (∀ a, 0 < f a ↔ P a) ∧ Arc G f = R := by
  let f := fun a => if P a then (preds R xs a).length + 1 else 0
  have act : ∀ a, 0 < f a ↔ P a := by
    intro a
    by_cases pa : P a <;> simp [f, pa]
  have rise : ∀ {a b}, R a b → Arc G f a b := by
    intro a b ab
    obtain ⟨adj, pa, pb⟩ := (o a b).mp (.inl ab)
    refine ⟨adj, (act a).mpr pa, ?_⟩
    simp only [f, if_pos pa, if_pos pb]
    exact Nat.succ_lt_succ (preds_rise acy ab (c a pa))
  refine ⟨f, ?_, act, ?_⟩
  · intro a b adj fa fb
    rcases (o a b).mpr ⟨adj, (act a).mp fa, (act b).mp fb⟩ with ab | ba
    · exact Nat.ne_of_lt (rise ab).2.2
    · exact Ne.symm (Nat.ne_of_lt (rise ba).2.2)
  · funext a b
    apply propext
    refine ⟨?_, rise⟩
    rintro ⟨adj, fa, less⟩
    rcases (o a b).mpr ⟨adj, (act a).mp fa, (act b).mp (Nat.lt_trans fa less)⟩ with ab | ba
    · exact ab
    · exact False.elim (Nat.lt_asymm less (rise ba).2.2)

theorem orientation_iff (c : ∀ x, P x → x ∈ xs) :
    Orients G P R ∧ Acyclic R ↔ ∃ h, Represents G P R h ∧
      ∀ k, Represents G P R k → h = k := by
  constructor
  · rintro ⟨o, acy⟩
    obtain ⟨f, ranked, act, arcs⟩ := ranked_from_orientation c o acy
    have cov : Covers xs f := fun x pos => c x ((act x).mp pos)
    obtain ⟨k, built, same, _⟩ := normalize cov ranked
    have rep : Represents G P R k := by
      refine ⟨built_legal built, fun x => (same.active x).symm.trans (act x), ?_⟩
      rw [← arcs]
      funext a b
      exact propext (same.arcs a b).symm
    exact ⟨k, rep, fun _ other => represented_unique rep other⟩
  · rintro ⟨_, rep, _⟩
    exact ⟨represented_orientation rep, represented_acyclic rep⟩

end Heights
