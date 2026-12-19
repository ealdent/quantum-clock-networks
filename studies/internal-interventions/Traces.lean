import Init

/-!
# Which schedules can share a clock label?

Each site occurs at most once per schedule.  A conflicting pair can be
detected by reversible operations on a single three-state probe.  Conversely,
swapping nonconflicting sites along a schedule leaves every allowed action
unchanged.  No enumeration of schedules or bound on graph size is used.
-/

namespace TraceOrder

variable {V : Type u} {W : Type v}

/-- Strict occurrence precedence.  For schedules with no repetitions this is
the ordinary strict order on the visited sites. -/
def Before (s : List V) (a b : V) : Prop := [a,b].Sublist s

def SameOrder (C : V → V → Prop) (s t : List V) : Prop :=
  ∀ a b, C a b → (Before s a b ↔ Before t a b)

def Compatible (C : V → V → Prop) (U : V → W → W) : Prop :=
  ∀ a b, ¬ C a b → ∀ w, U b (U a w) = U a (U b w)

def run (U : V → W → W) (s : List V) (w : W) : W :=
  s.foldl (fun x i => U i x) w

theorem run_cons (U : V → W → W) (i : V) (s : List V) (w : W) :
    run U (i :: s) w = run U s (U i w) := rfl

theorem run_append (U : V → W → W) (s t : List V) (w : W) :
    run U (s ++ t) w = run U t (run U s w) :=
  List.foldl_append

theorem commute_prefix {C : V → V → Prop} {U : V → W → W} (hU : Compatible C U)
    (a : V) (s : List V) (h : ∀ b ∈ s, ¬ C b a) (w : W) :
    U a (run U s w) = run U s (U a w) := by
  induction s generalizing w with
  | nil => rfl
  | cons b s ih =>
    rw [run_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      hU b a (h b (List.mem_cons_self ..)), run_cons]

theorem before_cons {s : List V} {a b i : V} :
    Before (i :: s) a b ↔ Before s a b ∨ (a = i ∧ b ∈ s) := by
  simp [Before, List.sublist_cons_iff, and_assoc, List.singleton_sublist]

theorem before_mem {s : List V} {a b : V} (h : Before s a b) :
    a ∈ s ∧ b ∈ s := by
  unfold Before at h
  exact ⟨h.mem (by simp), h.mem (by simp)⟩

/-- One direction of order preservation is enough.  Move the first site of
the left schedule across the prefix preceding it on the right. -/
theorem run_of_order {C : V → V → Prop} {U : V → W → W} (hU : Compatible C U)
    {s t : List V} (hs : s.Nodup) (ht : t.Nodup)
    (same : ∀ a, a ∈ s ↔ a ∈ t)
    (ord : ∀ a b, C a b → Before t a b → Before s a b)
    (w : W) : run U s w = run U t w := by
  induction s generalizing t w with
  | nil =>
    have h : t = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun a ha => List.not_mem_nil ((same a).mpr ha))
    subst t
    rfl
  | cons i s ih =>
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ((same i).mp (List.mem_cons_self ..))
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hs
    have perm : (p ++ i :: q).Perm (i :: (p ++ q)) := List.perm_middle
    obtain ⟨hi', htail⟩ := List.nodup_cons.mp (perm.nodup_iff.mp ht)
    have hprefix : ∀ a ∈ p, ¬ C a i := by
      intro a ha hC
      have hbefore : Before (p ++ i :: q) a i :=
        (List.singleton_sublist.mpr ha).append
          (List.singleton_sublist.mpr (List.mem_cons_self ..))
      rcases before_cons.mp (ord a i hC hbefore) with h | h
      · exact hi (before_mem h).2
      · exact hi h.2
    have same' : ∀ a, a ∈ s ↔ a ∈ p ++ q := by
      intro a
      by_cases hai : a = i
      · subst a
        exact iff_of_false hi hi'
      · simpa only [List.mem_cons, hai, false_or] using
          ((same a).trans perm.mem_iff)
    have ord' : ∀ a b, C a b → Before (p ++ q) a b → Before s a b := by
      intro a b hC h
      have sub := (List.Sublist.refl p).append (List.sublist_cons_self i q)
      rcases before_cons.mp (ord a b hC (List.Sublist.trans h sub)) with h' | h'
      · exact h'
      · exact False.elim (hi' (h'.1 ▸ (before_mem h).1))
    rw [run_cons, ih hs htail same' ord', run_append, run_append, run_cons,
      commute_prefix hU i p hprefix]

theorem run_of_same_order {C : V → V → Prop} {U : V → W → W} (hU : Compatible C U)
    {s t : List V} (hs : s.Nodup) (ht : t.Nodup) (same : ∀ a, a ∈ s ↔ a ∈ t)
    (ord : SameOrder C s t) (w : W) : run U s w = run U t w :=
  run_of_order hU hs ht same (fun a b hC => (ord a b hC).mpr) w

/-- A single three-dimensional subspace suffices for a separating experiment. -/
inductive Probe where
  | idle | marked | seen
  deriving DecidableEq

open Probe

def mark : Probe → Probe
  | idle => marked
  | marked => idle
  | seen => seen

def readMark : Probe → Probe
  | idle => idle
  | marked => seen
  | seen => marked

variable [DecidableEq V]

/-- Only the two endpoints act on the probe. -/
def test (a b i : V) : Probe → Probe :=
  if i = a then mark else if i = b then readMark else id

theorem test_involutive (a b i : V) (x : Probe) :
    test a b i (test a b i x) = x := by
  unfold test
  split
  · cases x <;> rfl
  · split
    · cases x <;> rfl
    · rfl

theorem test_compatible {C : V → V → Prop} {a b : V}
    (hab : C a b) (hba : C b a) : Compatible C (test a b) := by
  intro i j hc x
  unfold test
  repeat' first | rfl | split | grind

theorem run_inactive {a b : V} {s : List V} (ha : a ∉ s) (hb : b ∉ s) (x : Probe) :
    run (test a b) s x = x := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.mem_cons, not_or] at ha hb
    rw [run_cons]
    have hi : test a b i = id := by simp [test, Ne.symm ha.1, Ne.symm hb.1]
    rw [hi]
    exact ih ha.2 hb.2

theorem read_when_marked {a b : V} {s : List V} (hs : s.Nodup) (ha : a ∉ s) :
    run (test a b) s marked = seen ↔ b ∈ s := by
  induction s with
  | nil => simp [run]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hs
    simp only [List.mem_cons, not_or] at ha
    rw [run_cons]
    by_cases h : b = i
    · subst b
      rw [run_inactive ha.2 hi]
      simp [test, Ne.symm ha.1, readMark]
    · have tid : test a b i = id := by simp [test, Ne.symm ha.1, Ne.symm h]
      rw [tid]
      simpa only [List.mem_cons, h, false_or] using ih hs ha.2

theorem test_detects (a b : V) {s : List V} (hs : s.Nodup) :
    run (test a b) s idle = seen ↔ Before s a b := by
  induction s with
  | nil => simp [run, Before]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hs
    rw [run_cons, before_cons]
    by_cases h : a = i
    · subst a
      have hno : ¬ Before s i b := fun h' => hi (before_mem h').1
      have step : test i b i idle = marked := by simp [test, mark]
      rw [step]
      simpa only [hno, false_or, true_and, eq_self] using read_when_marked hs hi
    · have step : test a b i idle = idle := by
        simp [test, Ne.symm h]
        split <;> rfl
      rw [step]
      simpa only [h, false_and, or_false] using ih hs

/-- For a fixed visited set, no order information besides the order of conflicting
pairs is needed.  Conversely, every one of those comparisons is necessary,
even if we only ask for correctness on involutions of a three-state system
started in one fixed state. -/
theorem order_iff_reversible_probes {C : V → V → Prop}
    (symm : ∀ a b, C a b → C b a) {s t : List V}
    (hs : s.Nodup) (ht : t.Nodup) (same : ∀ a, a ∈ s ↔ a ∈ t) :
    SameOrder C s t ↔
      ∀ U : V → Probe → Probe, Compatible C U →
        (∀ i x, U i (U i x) = x) → run U s idle = run U t idle := by
  constructor
  · intro ord U hU _
    exact run_of_same_order hU hs ht same ord idle
  · intro eqs a b hab
    rw [← test_detects a b hs, ← test_detects a b ht]
    rw [eqs (test a b) (test_compatible hab (symm _ _ hab)) (test_involutive a b)]

/-- The canonical label stores the visited mask and the oriented conflict edges.
The mask is needed for isolated sites. -/
def label (C : V → V → Prop) (s : List V) : (V → Prop) × (V → V → Prop) :=
  (fun i => i ∈ s, fun i j => C i j ∧ Before s i j)

omit [DecidableEq V] in
theorem label_eq_iff {C : V → V → Prop} {s t : List V} :
    label C s = label C t ↔ (∀ a, a ∈ s ↔ a ∈ t) ∧ SameOrder C s t := by
  constructor
  · intro h
    constructor
    · intro a
      exact Iff.of_eq (congrArg (fun x => x.1 a) h)
    · intro a b hc
      have eq : (C a b ∧ Before s a b) = (C a b ∧ Before t a b) :=
        congrArg (fun x => x.2 a b) h
      simpa only [hc, true_and] using Iff.of_eq eq
  · rintro ⟨same, ord⟩
    apply Prod.ext
    · exact funext (fun a => propext (same a))
    · apply funext
      intro a
      apply funext
      intro b
      apply propext
      exact ⟨fun h => ⟨h.1, (ord a b h.1).mp h.2⟩,
        fun h => ⟨h.1, (ord a b h.1).mpr h.2⟩⟩

theorem test_site_compatible {C : V → V → Prop} (a : V) :
    Compatible C (test a a) := by
  intro i j _ x
  unfold test
  repeat' first | rfl | split

theorem test_site (a : V) {s : List V} (hs : s.Nodup) :
    run (test a a) s idle = marked ↔ a ∈ s := by
  induction s with
  | nil => simp [run]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hs
    rw [run_cons]
    by_cases h : a = i
    · subst a
      rw [run_inactive hi hi]
      simp [test, mark]
    · have step : test a a i idle = idle := by simp [test, Ne.symm h]
      rw [step]
      simpa only [List.mem_cons, h, false_or] using ih hs

/-- Equivalence without assuming equal masks. -/
theorem label_iff_reversible_probes {C : V → V → Prop}
    (symm : ∀ a b, C a b → C b a) {s t : List V}
    (hs : s.Nodup) (ht : t.Nodup) :
    label C s = label C t ↔
      ∀ U : V → Probe → Probe, Compatible C U →
        (∀ i x, U i (U i x) = x) → run U s idle = run U t idle := by
  rw [label_eq_iff]
  constructor
  · intro h
    exact (order_iff_reversible_probes symm hs ht h.1).mp h.2
  · intro eqs
    have same : ∀ a, a ∈ s ↔ a ∈ t := by
      intro a
      rw [← test_site a hs, ← test_site a ht,
        eqs (test a a) (test_site_compatible a) (test_involutive a a)]
    exact ⟨same, (order_iff_reversible_probes symm hs ht same).mpr eqs⟩

/-- Only identity and single-site or single-edge probes are required for
distinguishing two different labels. -/
theorem label_iff_local_tests {C : V → V → Prop}
    (symm : ∀ a b, C a b → C b a) {s t : List V}
    (hs : s.Nodup) (ht : t.Nodup) :
    label C s = label C t ↔
      ∀ a b, a = b ∨ C a b → run (test a b) s idle = run (test a b) t idle := by
  constructor
  · intro eq a b hab
    apply (label_iff_reversible_probes symm hs ht).mp eq _ _ (test_involutive a b)
    rcases hab with rfl | hc
    · exact test_site_compatible a
    · exact test_compatible hc (symm a b hc)
  · intro eq
    apply label_eq_iff.mpr
    constructor
    · intro a
      rw [← test_site a hs, ← test_site a ht, eq a a (Or.inl rfl)]
    · intro a b hc
      rw [← test_detects a b hs, ← test_detects a b ht, eq a b (Or.inr hc)]

theorem subset_length {A : Type v} {l r : List A} (hl : l.Nodup) (sub : l ⊆ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons i s ih =>
    obtain ⟨p, q, rfl⟩ := List.append_of_mem (sub (List.mem_cons_self ..))
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hl
    have sub' : s ⊆ p ++ q := by
      intro a ha
      have hm := sub (List.mem_cons_of_mem i ha)
      have hai : a ≠ i := fun h => hi (h ▸ ha)
      simpa only [List.mem_append, List.mem_cons, hai, false_or] using hm
    have len := ih hs sub'
    simp only [List.length_cons, List.length_append] at *
    omega

/-- Any finite list of available clock labels must have length at least the
number of schedules exhibited with distinct canonical labels, if every
single-site and conflict-edge probe can be decoded from the endpoint.
The decoder may depend on the probe. -/
theorem endpoint_bound {C : V → V → Prop} (symm : ∀ a b, C a b → C b a)
    (schedules : List (List V)) (valid : ∀ s ∈ schedules, s.Nodup)
    (distinct : (schedules.map (label C)).Nodup)
    (endpoint : List V → W) (available : List W)
    (uses : ∀ s ∈ schedules, endpoint s ∈ available)
    (exactness : ∀ a b, a = b ∨ C a b →
      ∃ readout : W → Probe, ∀ s ∈ schedules, readout (endpoint s) = run (test a b) s idle) :
    schedules.length ≤ available.length := by
  have nd : (schedules.map endpoint).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at distinct ⊢
    apply distinct.imp_of_mem
    intro s t hs ht neq h
    apply neq
    apply (label_iff_local_tests symm (valid s hs) (valid t ht)).mpr
    intro a b hab
    obtain ⟨readout, hread⟩ := exactness a b hab
    rw [← hread s hs, ← hread t ht, h]
  have sub : schedules.map endpoint ⊆ available := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact uses s hs
  simpa only [List.length_map] using subset_length nd sub

end TraceOrder
