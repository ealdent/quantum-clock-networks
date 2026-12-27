import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/- A dial is a space of readings. This file shows what follows when any
   three readings have a middle one and a small change of the readings does
   not alter which one it is. No order, number or time is assumed. -/
namespace Line
open Set Topology

variable {K : Type*} [TopologicalSpace K]

/-- `M x y z` says that y is between x and z. `D x y` says that two
    readings can be told apart. Of three readings that can be told apart
    exactly one is between the others, and this is stable: a small change
    of the readings alters neither a yes nor a no. -/
structure Steady (D : K → K → Prop) (M : K → K → K → Prop) : Prop where
  symm : ∀ {x y z}, M x y z → M z y x
  apart : ∀ {x y z}, M x y z → D x y ∧ D x z
  some : ∀ {x y z}, D x y → D y z → D x z → M x y z ∨ M y z x ∨ M z x y
  only : ∀ {x y z}, M x y z → ¬ M y z x
  yes : IsOpen {p : K × K × K | M p.1 p.2.1 p.2.2}
  no : IsOpen {p : K × K × K | D p.1 p.2.1 ∧ D p.2.1 p.2.2 ∧ ¬ M p.1 p.2.1 p.2.2}

/-- The rule read off a measure of difference: y is between x and z when
    x and z differ from each other more than either differs from y. -/
def nearer (f : K → K → ℝ) (x y z : K) : Prop := f x y < f x z ∧ f y z < f x z

/-- **A continuous measure of difference without ties gives a steady
    rule.** The one condition is that among three readings that differ, one
    pair always differs strictly most. -/
theorem of_difference (f : K → K → ℝ) (cont : Continuous fun p : K × K => f p.1 p.2)
    (symm : ∀ x y, f x y = f y x) (pos : ∀ x y, 0 ≤ f x y)
    (same : ∀ x y z, f x y = 0 → f x z = f y z)
    (ties : ∀ x y z, 0 < f x y → 0 < f y z → 0 < f x z →
      nearer f x y z ∨ nearer f y z x ∨ nearer f z x y) :
    Steady (fun x y => 0 < f x y) (nearer f) where
  symm := fun {x y z} h => ⟨by rw [symm z y, symm z x]; exact h.2, by rw [symm y x, symm z x]; exact h.1⟩
  apart := by
    intro x y z h
    refine ⟨lt_of_le_of_ne (pos _ _) fun e => ?_, lt_of_le_of_lt (pos _ _) h.1⟩
    have := h.2
    rw [same x y z e.symm] at this
    exact lt_irrefl _ this
  some := ties _ _ _
  only := by
    rintro x y z ⟨h1, _⟩ ⟨_, h4⟩
    rw [symm z x, symm y x] at h4
    exact lt_asymm h1 h4
  yes := by
    have c1 : Continuous fun p : K × K × K => f p.1 p.2.1 :=
      cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have c2 : Continuous fun p : K × K × K => f p.1 p.2.2 :=
      cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have c3 : Continuous fun p : K × K × K => f p.2.1 p.2.2 := cont.comp continuous_snd
    exact (isOpen_lt c1 c2).inter (isOpen_lt c3 c2)
  no := by
    have c1 : Continuous fun p : K × K × K => f p.1 p.2.1 :=
      cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have c2 : Continuous fun p : K × K × K => f p.1 p.2.2 :=
      cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have c3 : Continuous fun p : K × K × K => f p.2.1 p.2.2 := cont.comp continuous_snd
    have open1 := isOpen_lt c1 (continuous_const (y := (0 : ℝ)))
    have : {p : K × K × K | 0 < f p.1 p.2.1 ∧ 0 < f p.2.1 p.2.2 ∧ ¬ nearer f p.1 p.2.1 p.2.2} =
        {p : K × K × K | 0 < f p.1 p.2.1} ∩ {p : K × K × K | 0 < f p.2.1 p.2.2} ∩
          {p : K × K × K | f p.1 p.2.2 < max (f p.1 p.2.1) (f p.2.1 p.2.2)} := by
      ext ⟨x, y, z⟩
      simp only [mem_setOf_eq, mem_inter_iff, lt_max_iff, nearer]
      constructor
      · rintro ⟨a, b, c⟩
        refine ⟨⟨a, b⟩, ?_⟩
        rcases (pos x z).eq_or_lt with e | e
        · exact Or.inl (e ▸ a)
        rcases ties x y z a b e with t | t | t
        · exact absurd t c
        · exact Or.inl (by have := t.2; rwa [symm z x, symm y x] at this)
        · exact Or.inr (by have := t.1; rwa [symm z x, symm z y] at this)
      · rintro ⟨⟨a, b⟩, c⟩
        exact ⟨a, b, fun h => c.elim (fun c => lt_asymm c h.1) fun c => lt_asymm c h.2⟩
    rw [this]
    exact ((isOpen_lt continuous_const c1).inter (isOpen_lt continuous_const c3)).inter
      (isOpen_lt c2 (c1.max c3))

/-! ## Readings that can all be told apart, on a dial without gaps -/

variable {M : K → K → K → Prop}

namespace Steady

theorem ne_left {x y z : K} (s : Steady (· ≠ ·) M) (h : M x y z) : x ≠ y := (s.apart h).1
theorem ne_ends {x y z : K} (s : Steady (· ≠ ·) M) (h : M x y z) : x ≠ z := (s.apart h).2
theorem ne_right {x y z : K} (s : Steady (· ≠ ·) M) (h : M x y z) : y ≠ z :=
  (s.ne_left (s.symm h)).symm

theorem open_far (s : Steady (· ≠ ·) M) (x y : K) : IsOpen {w | M x y w} :=
  s.yes.preimage (f := fun w => (x, y, w)) (by fun_prop)
theorem open_mid (s : Steady (· ≠ ·) M) (x z : K) : IsOpen {w | M x w z} :=
  s.yes.preimage (f := fun w => (x, w, z)) (by fun_prop)
theorem open_near (s : Steady (· ≠ ·) M) {x y : K} (h : x ≠ y) : IsOpen {w | y ≠ w ∧ ¬ M x y w} := by
  have := s.no.preimage (f := fun w => (x, y, w)) (by fun_prop)
  simpa [h] using this
theorem open_out (s : Steady (· ≠ ·) M) (x z : K) : IsOpen {w | x ≠ w ∧ w ≠ z ∧ ¬ M x w z} :=
  s.no.preimage (f := fun w => (x, w, z)) (by fun_prop)

/-- On a dial without gaps, a yes-or-no question that is stable on one side
    of y and at y itself has the same answer throughout that side. -/
theorem carry [PreconnectedSpace K] {y : K} {P Q A B : Set K} (oP : IsOpen P) (oQ : IsOpen Q)
    (oA : IsOpen A) (oB : IsOpen B) (yP : y ∉ P) (cover : ∀ w, w ≠ y → w ∈ P ∨ w ∈ Q)
    (PQ : ∀ w ∈ P, w ∉ Q) (yA : y ∈ A) (AB : ∀ w ∈ P, w ∈ A ∨ w ∈ B)
    (not : ∀ w ∈ P, w ∈ A → w ∉ B) : ∀ w ∈ P, w ∈ A := by
  have clopen : IsClopen (P ∩ B) := by
    refine ⟨⟨?_⟩, oP.inter oB⟩
    have : (P ∩ B)ᶜ = Q ∪ A := by
      ext w
      simp only [mem_compl_iff, mem_inter_iff, mem_union, not_and]
      constructor
      · intro h
        by_cases e : w = y
        · exact Or.inr (e ▸ yA)
        rcases cover w e with p | q
        · exact Or.inr ((AB w p).resolve_right (h p))
        · exact Or.inl q
      · rintro (q | a) p
        · exact absurd q (PQ w p)
        · exact not w p a
    rw [this]
    exact oQ.union oA
  rcases isClopen_iff.mp clopen with e | e
  · intro w p
    refine (AB w p).resolve_right fun b => ?_
    have : w ∈ P ∩ B := ⟨p, b⟩
    rw [e] at this
    exact this
  · exact absurd ((e ▸ mem_univ y : y ∈ P ∩ B)).1 yP

variable [PreconnectedSpace K] (s : Steady (· ≠ ·) M)
include s

/-- If y separates a from c, a from z and c from z, then z is between a and c. -/
theorem leg {a c y z : K} (ac : M a y c) (az : M a y z) (cz : M c y z) : M a z c := by
  have ay := s.ne_left ac
  have cy := s.ne_left cz
  refine carry (y := y) (P := {w | M a y w} ∩ {w | M c y w})
    (Q := {w | y ≠ w ∧ ¬ M a y w} ∪ {w | y ≠ w ∧ ¬ M c y w})
    (A := {w | M a w c}) (B := {w | a ≠ w ∧ w ≠ c ∧ ¬ M a w c})
    ((s.open_far a y).inter (s.open_far c y)) ((s.open_near ay).union (s.open_near cy))
    (s.open_mid a c) (s.open_out a c) ?_ ?_ ?_ ac ?_ ?_ z ⟨az, cz⟩
  · exact fun h => s.ne_right h.1 rfl
  · intro w hw
    by_cases h1 : M a y w
    · by_cases h2 : M c y w
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨hw.symm, h2⟩)
    · exact Or.inr (Or.inl ⟨hw.symm, h1⟩)
  · rintro w ⟨h1, h2⟩ (h | h)
    · exact h.2 h1
    · exact h.2 h2
  · rintro w ⟨h1, h2⟩
    by_cases h : M a w c
    · exact Or.inl h
    · exact Or.inr ⟨s.ne_ends h1, (s.ne_ends h2).symm, h⟩
  · exact fun w _ h h' => h'.2.2 h

/-- No reading separates three others from one another. -/
theorem tripod {a c y z : K} (ac : M a y c) (az : M a y z) : ¬ M c y z := fun cz =>
  s.only (s.symm (s.leg ac az cz)) (s.leg (s.symm cz) (s.symm az) (s.symm ac))

/-- Half of the next statement. -/
theorem between_near {a c y z : K} (ac : M a y c) (yz : y ≠ z) (h1 : ¬ M a y z) (h2 : ¬ M c y z) :
    M a z c := by
  have ay := s.ne_left ac
  have cy := (s.ne_right ac).symm
  refine carry (y := y) (P := {w | y ≠ w ∧ ¬ M a y w} ∩ {w | y ≠ w ∧ ¬ M c y w})
    (Q := {w | M a y w} ∪ {w | M c y w})
    (A := {w | M a w c}) (B := {w | a ≠ w ∧ w ≠ c ∧ ¬ M a w c})
    ((s.open_near ay).inter (s.open_near cy)) ((s.open_far a y).union (s.open_far c y))
    (s.open_mid a c) (s.open_out a c) ?_ ?_ ?_ ac ?_ ?_ z ⟨⟨yz, h1⟩, ⟨yz, h2⟩⟩
  · exact fun h => h.1.1 rfl
  · intro w hw
    by_cases h1 : M a y w
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : M c y w
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨⟨hw.symm, h1⟩, ⟨hw.symm, h2⟩⟩
  · rintro w ⟨h1, h2⟩ (h | h)
    · exact h1.2 h
    · exact h2.2 h
  · rintro w ⟨h1, h2⟩
    by_cases h : M a w c
    · exact Or.inl h
    · refine Or.inr ⟨?_, ?_, h⟩
      · rintro rfl; exact h2.2 (s.symm ac)
      · rintro rfl; exact h1.2 ac
  · exact fun w _ h h' => h'.2.2 h

/-- The other half. -/
theorem slide {a c y z : K} (ac : M a y c) (yz : y ≠ z) (h2 : ¬ M c y z) (azc : M a z c) :
    M y z c := by
  by_contra bad
  have cy := (s.ne_right ac).symm
  have zc := s.ne_right azc
  have := carry (y := y) (P := {w | M c y w}) (Q := {w | y ≠ w ∧ ¬ M c y w})
    (A := {w | z ≠ w ∧ ¬ M c z w}) (B := {w | M c z w})
    (s.open_far c y) (s.open_near cy) (s.open_near zc.symm) (s.open_far c z)
    (fun h => s.ne_right h rfl) (fun w hw => by
      by_cases h : M c y w
      · exact Or.inl h
      · exact Or.inr ⟨hw.symm, h⟩) (fun w h h' => h'.2 h)
    ⟨yz.symm, fun h => bad (s.symm h)⟩ (fun w h => by
      by_cases h' : M c z w
      · exact Or.inr h'
      · exact Or.inl ⟨by rintro rfl; exact h2 h, h'⟩) (fun w _ h h' => h.2 h') a (s.symm ac)
  exact this.2 (s.symm azc)

/-- **A middle reading has exactly two sides.** If y is between a and c,
    every other reading is beyond y from one of them and not from the other. -/
theorem sides {a c y z : K} (ac : M a y c) (yz : y ≠ z) : M a y z ↔ ¬ M c y z := by
  refine ⟨fun h => s.tripod ac h, fun h2 => ?_⟩
  by_contra h1
  have azc := s.between_near ac yz h1 h2
  have p := s.slide ac yz h2 azc
  have q := s.slide (s.symm ac) yz h1 (s.symm azc)
  exact s.tripod azc (s.symm q) (s.symm p)

/-- The order in which p comes before q. A reading x with p between x and q
    is on the far side of p. -/
def before (M : K → K → K → Prop) (p q x y : K) : Prop :=
  (M x p q ∧ M y p q ∧ M x y p) ∨ (M x p q ∧ ¬ M y p q) ∨
    (¬ M x p q ∧ ¬ M y p q ∧ ((x = p ∧ y ≠ p) ∨ M p x y))

/-- On one side of p, or not. -/
theorem beyond {p q x y : K} (x1 : M x p q) (y1 : ¬ M y p q) (yp : y ≠ p) : M x p y :=
  (s.sides x1 yp.symm).mpr fun h => y1 (s.symm h)

/-- Both on the far side of p, or both not: then p is not between them. -/
theorem same_far {p q x y : K} (x1 : M x p q) (y1 : M y p q) : ¬ M x p y := fun h =>
  s.tripod x1 h (s.symm y1)

theorem same_near {p q x y : K} (pq : p ≠ q) (x1 : ¬ M x p q) (y1 : ¬ M y p q) : ¬ M x p y := by
  intro h
  exact x1 ((s.sides h pq).mpr y1)

theorem total {p q x y : K} (pq : p ≠ q) (h : x ≠ y) :
    before M p q x y ∨ before M p q y x := by
  unfold before
  by_cases a : M x p q <;> by_cases b : M y p q
  · have := s.same_far a b
    rcases s.some h (s.ne_left b) (s.ne_left a) with t | t | t
    · exact Or.inl (Or.inl ⟨a, b, t⟩)
    · exact absurd (s.symm t) this
    · exact Or.inr (Or.inl ⟨b, a, s.symm t⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨a, b⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨b, a⟩))
  · by_cases xp : x = p
    · exact Or.inl (Or.inr (Or.inr ⟨a, b, Or.inl ⟨xp, fun e => h (xp.trans e.symm)⟩⟩))
    by_cases yp : y = p
    · exact Or.inr (Or.inr (Or.inr ⟨b, a, Or.inl ⟨yp, xp⟩⟩))
    have := s.same_near pq a b
    rcases s.some h yp xp with t | t | t
    · exact Or.inr (Or.inr (Or.inr ⟨b, a, Or.inr (s.symm t)⟩))
    · exact absurd (s.symm t) this
    · exact Or.inl (Or.inr (Or.inr ⟨a, b, Or.inr t⟩))

omit [PreconnectedSpace K] in
theorem irrefl (p q x : K) : ¬ before M p q x x := by
  rintro (⟨_, _, h⟩ | ⟨h, h'⟩ | ⟨_, _, ⟨h, h'⟩ | h⟩)
  · exact s.ne_left h rfl
  · exact h' h
  · exact h' h
  · exact s.ne_right h rfl

/-- Two steps the same way put the middle one between. -/
theorem chain {p q x y z : K} (h : before M p q x y) (h' : before M p q y z) : M x y z := by
  have flip : ∀ {a b c : K}, M a b c → ¬ M b a c := fun h1 h2 => s.only (s.symm h1) h2
  -- y lies between p and one of the others, so it separates them
  rcases h with ⟨x1, y1, t⟩ | ⟨x1, y1⟩ | ⟨x1, y1, t⟩
  · have yz : y ≠ z := by rintro rfl; exact s.irrefl p q y h'
    refine (s.sides t yz).mpr fun bad => ?_
    rcases h' with ⟨_, _, t'⟩ | ⟨_, z1⟩ | ⟨y2, _⟩
    · exact s.only bad t'
    · by_cases zp : z = p
      · exact s.ne_ends bad zp.symm
      · exact flip bad (s.beyond y1 z1 zp)
    · exact y2 y1
  · rcases h' with ⟨y2, _⟩ | ⟨y2, _⟩ | ⟨_, z1, ⟨rfl, zp⟩ | t'⟩
    · exact absurd y2 y1
    · exact absurd y2 y1
    · exact s.beyond x1 z1 zp
    · have xpy := s.beyond x1 y1 (s.ne_left t').symm
      have yx : y ≠ x := (s.ne_ends xpy).symm
      exact s.symm ((s.sides (s.symm t') yx).mpr fun bad => s.only xpy bad)
  · have yp : y ≠ p := by
      rcases t with ⟨_, h⟩ | t
      · exact h
      · exact (s.ne_ends t).symm
    rcases h' with ⟨y2, _⟩ | ⟨y2, _⟩ | ⟨_, z1, ⟨e, _⟩ | t'⟩
    · exact absurd y2 y1
    · exact absurd y2 y1
    · exact absurd e yp
    · rcases t with ⟨rfl, _⟩ | t
      · exact t'
      · exact s.symm ((s.sides (s.symm t') (s.ne_right t).symm).mpr fun bad =>
          s.only t (s.symm bad))

theorem asymm {p q x y : K} (h : before M p q x y) : ¬ before M p q y x := fun h' =>
  s.ne_ends (s.chain h h') rfl

theorem trans {p q x y z : K} (pq : p ≠ q) (h : before M p q x y) (h' : before M p q y z) :
    before M p q x z := by
  have m := s.chain h h'
  exact (s.total pq (s.ne_ends m)).resolve_right fun back => s.only (s.chain back h) m

/-- **The readings are in a line.** The rule is the betweenness of an order. -/
theorem betw {p q x y z : K} (pq : p ≠ q) :
    M x y z ↔ (before M p q x y ∧ before M p q y z) ∨ (before M p q z y ∧ before M p q y x) := by
  constructor
  · intro m
    rcases s.total pq (s.ne_left m) with a | a <;> rcases s.total pq (s.ne_right m) with b | b
    · exact Or.inl ⟨a, b⟩
    · exfalso
      rcases s.total pq (s.ne_ends m) with c | c
      · exact s.only m (s.symm (s.chain c b))
      · exact s.only (s.chain c a) m
    · exfalso
      rcases s.total pq (s.ne_ends m) with c | c
      · exact s.only (s.symm m) (s.chain a c)
      · exact s.only m (s.chain b c)
    · exact Or.inr ⟨b, a⟩
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact s.chain a b
    · exact s.symm (s.chain a b)

/-! ## The sides are open, and stretches have no gaps -/

theorem open_after {p q : K} (pq : p ≠ q) (x : K) : IsOpen {y | before M p q x y} := by
  by_cases h : ∃ w, before M p q w x
  · obtain ⟨w, hw⟩ := h
    have : {y | before M p q x y} = {y | M w x y} := by
      ext y
      constructor
      · exact fun h => s.chain hw h
      · intro h
        rcases (s.betw pq).mp h with ⟨_, b⟩ | ⟨_, b⟩
        · exact b
        · exact absurd b (s.asymm hw)
    rw [this]; exact s.open_far w x
  · have none : ∀ w, w ≠ x → before M p q x w := fun w hw =>
      (s.total pq hw).resolve_left fun b => h ⟨w, b⟩
    by_cases e : ∃ w, w ≠ x
    · obtain ⟨w, hw⟩ := e
      have : {y | before M p q x y} = {y | x ≠ y ∧ ¬ M w x y} := by
        ext y
        constructor
        · intro b
          refine ⟨fun e => s.irrefl p q x (e ▸ b), fun m => ?_⟩
          rcases (s.betw pq).mp m with ⟨a, _⟩ | ⟨a, _⟩
          · exact h ⟨_, a⟩
          · exact h ⟨_, a⟩
        · exact fun b => none y b.1.symm
      rw [this]; exact s.open_near hw
    · push_neg at e
      have : {y | before M p q x y} = ∅ := by
        ext y; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        rw [e y]; exact s.irrefl p q x
      rw [this]; exact isOpen_empty

theorem open_before {p q : K} (pq : p ≠ q) (x : K) : IsOpen {y | before M p q y x} := by
  by_cases h : ∃ w, before M p q x w
  · obtain ⟨w, hw⟩ := h
    have : {y | before M p q y x} = {y | M w x y} := by
      ext y
      constructor
      · exact fun h => s.symm (s.chain h hw)
      · intro h
        rcases (s.betw pq).mp h with ⟨a, _⟩ | ⟨a, _⟩
        · exact absurd a (s.asymm hw)
        · exact a
    rw [this]; exact s.open_far w x
  · have none : ∀ w, w ≠ x → before M p q w x := fun w hw =>
      (s.total pq hw).resolve_right fun b => h ⟨w, b⟩
    by_cases e : ∃ w, w ≠ x
    · obtain ⟨w, hw⟩ := e
      have : {y | before M p q y x} = {y | x ≠ y ∧ ¬ M w x y} := by
        ext y
        constructor
        · intro b
          refine ⟨fun e => s.irrefl p q x (e ▸ b), fun m => ?_⟩
          rcases (s.betw pq).mp m with ⟨_, a⟩ | ⟨_, a⟩
          · exact h ⟨_, a⟩
          · exact h ⟨_, a⟩
        · exact fun b => none y b.1.symm
      rw [this]; exact s.open_near hw
    · push_neg at e
      have : {y | before M p q y x} = ∅ := by
        ext y; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        rw [e y]; exact s.irrefl p q x
      rw [this]; exact isOpen_empty

/-- **Between means that every unbroken route passes through.** A reading y
    is between x and z exactly when it is neither of them and every
    connected set of readings that contains x and z contains y. The right
    side does not mention the rule. -/
theorem route {x y z : K} :
    M x y z ↔ x ≠ y ∧ y ≠ z ∧ ∀ C : Set K, IsPreconnected C → x ∈ C → z ∈ C → y ∈ C := by
  constructor
  · intro m
    refine ⟨s.ne_left m, s.ne_right m, fun C con xC zC => ?_⟩
    by_contra yC
    obtain ⟨w, _, h1, h2⟩ := con _ _ (s.open_far x y) (s.open_near (s.ne_left m))
      (fun w hw => by
        by_cases h : M x y w
        · exact Or.inl h
        · exact Or.inr ⟨fun e => yC (e ▸ hw), h⟩)
      ⟨z, zC, m⟩ ⟨x, xC, (s.ne_left m).symm, fun h => s.ne_ends h rfl⟩
    exact h2.2 h1
  · rintro ⟨xy, yz, all⟩
    by_contra no
    by_cases xz : x = z
    · have := all {x} isPreconnected_singleton rfl xz.symm
      exact xy this.symm
    -- the stretch from x to z is connected and misses y
    have stretch : IsPreconnected {w | w = x ∨ w = z ∨ M x w z} := by
      -- two disjoint open pieces of a stretch that starts at x, one with x and one with w
      have key : ∀ (U V : Set K) (w : K), IsOpen U → IsOpen V → x ≠ w →
          (∀ v, v = x ∨ v = w ∨ M x v w → v ∈ U ∨ v ∈ V) → x ∈ U → w ∈ V →
          ∃ v, (v = x ∨ v = w ∨ M x v w) ∧ v ∈ U ∧ v ∈ V := by
        intro U V w oU oV xw cover xU wV
        by_contra none
        push_neg at none
        have clopen : IsClopen ({v | before M x w v x} ∪ (U ∩ {v | before M x w v w})) := by
          refine ⟨⟨?_⟩, (s.open_before xw x).union (oU.inter (s.open_before xw w))⟩
          have start : before M x w x w := by
            refine (s.total xw xw).resolve_right fun b => ?_
            rcases b with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | h⟩
            · exact s.ne_ends h rfl
            · exact s.ne_ends h rfl
            · exact xw h.symm
            · exact s.ne_ends h rfl
          have : ({v | before M x w v x} ∪ (U ∩ {v | before M x w v w}))ᶜ =
              {v | before M x w w v} ∪ (V ∩ {v | before M x w x v}) := by
            ext v
            simp only [mem_compl_iff, mem_union, mem_inter_iff, mem_setOf_eq, not_or, not_and]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases vw : v = w
              · subst vw; exact Or.inr ⟨wV, start⟩
              by_cases vx : v = x
              · subst vx; exact absurd start (h2 xU)
              have xv := (s.total xw vx).resolve_left h1
              rcases s.total xw vw with h | h
              · refine Or.inr ⟨(cover v (Or.inr (Or.inr (s.chain xv h)))).resolve_left
                  fun u => h2 u h, xv⟩
              · exact Or.inl h
            · rintro (h | ⟨h1, h2⟩)
              · exact ⟨fun h' => s.asymm start (s.trans xw h h'), fun _ => s.asymm h⟩
              · refine ⟨s.asymm h2, fun u h => ?_⟩
                exact none v (Or.inr (Or.inr (s.chain h2 h))) u h1
          rw [this]
          exact (s.open_after xw w).union (oV.inter (s.open_after xw x))
        have start : before M x w x w := by
          refine (s.total xw xw).resolve_right fun b => ?_
          rcases b with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩ | h⟩
          · exact s.ne_ends h rfl
          · exact s.ne_ends h rfl
          · exact xw h.symm
          · exact s.ne_ends h rfl
        rcases isClopen_iff.mp clopen with e | e
        · have : x ∈ ({v | before M x w v x} ∪ (U ∩ {v | before M x w v w})) := Or.inr ⟨xU, start⟩
          rw [e] at this; exact this
        · have : w ∈ ({v | before M x w v x} ∪ (U ∩ {v | before M x w v w})) := e ▸ mem_univ w
          rcases this with h | h
          · exact s.asymm start h
          · exact s.irrefl _ _ _ h.2
      -- a shorter stretch is part of a longer one
      have part : ∀ w, (w = x ∨ w = z ∨ M x w z) → ∀ v, (v = x ∨ v = w ∨ M x v w) →
          (v = x ∨ v = z ∨ M x v z) := by
        rintro w (rfl | rfl | hw) v (rfl | rfl | hv)
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact absurd rfl (s.ne_ends hv)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hv)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hw)
        · refine Or.inr (Or.inr ?_)
          rcases (s.betw xz).mp hw with ⟨a, b⟩ | ⟨a, b⟩ <;>
            rcases (s.betw xz).mp hv with ⟨c, d⟩ | ⟨c, d⟩
          · exact s.chain c (s.trans xz d b)
          · exact absurd (s.trans xz c d) (s.asymm a)
          · exact absurd (s.trans xz c d) (s.asymm b)
          · exact s.symm (s.chain (s.trans xz a c) d)
      intro U V oU oV cover ⟨a, ha, aU⟩ ⟨b, hb, bV⟩
      rcases cover (Or.inl rfl : x ∈ {w | w = x ∨ w = z ∨ M x w z}) with xU | xV
      · by_cases xb : x = b
        · exact ⟨x, Or.inl rfl, xU, xb ▸ bV⟩
        obtain ⟨v, hv, u⟩ := key U V b oU oV xb (fun v hv => cover (part b hb v hv)) xU bV
        exact ⟨v, part b hb v hv, u⟩
      · by_cases xa : x = a
        · exact ⟨x, Or.inl rfl, xa ▸ aU, xV⟩
        obtain ⟨v, hv, u⟩ := key V U a oV oU xa (fun v hv => (cover (part a ha v hv)).symm) xV aU
        exact ⟨v, part a ha v hv, u.2, u.1⟩
    rcases all _ stretch (Or.inl rfl) (Or.inr (Or.inl rfl)) with h | h | h
    · exact xy h.symm
    · exact yz h
    · exact no h

/-- **Any two steady rules agree.** The order does not depend on the
    quantity that was used to find it. -/
theorem unique {M' : K → K → K → Prop} (s' : Steady (· ≠ ·) M') (x y z : K) :
    M x y z ↔ M' x y z := s.route.trans s'.route.symm

/-- **The readings form a line.** A steady rule on a dial without gaps is
    the betweenness of a linear order, and before and after are open. -/
theorem line : ∃ o : LinearOrder K, (∀ x y z, M x y z ↔ (o.lt x y ∧ o.lt y z) ∨ (o.lt z y ∧ o.lt y x)) ∧
    ∀ x, IsOpen {y | o.lt x y} ∧ IsOpen {y | o.lt y x} := by
  classical
  by_cases h : ∃ p q : K, p ≠ q
  · obtain ⟨p, q, pq⟩ := h
    let o : LinearOrder K :=
      { le := fun x y => x = y ∨ before M p q x y
        lt := before M p q
        le_refl := fun x => Or.inl rfl
        le_trans := by
          rintro x y z (rfl | h) (rfl | h')
          · exact Or.inl rfl
          · exact Or.inr h'
          · exact Or.inr h
          · exact Or.inr (s.trans pq h h')
        lt_iff_le_not_ge := fun x y => by
          constructor
          · refine fun h => ⟨Or.inr h, ?_⟩
            rintro (rfl | h')
            · exact s.irrefl p q _ h
            · exact s.asymm h h'
          · rintro ⟨rfl | h, h'⟩
            · exact absurd (Or.inl rfl) h'
            · exact h
        le_antisymm := by
          rintro x y (rfl | h) (h' | h')
          · rfl
          · rfl
          · exact h'.symm
          · exact absurd h' (s.asymm h)
        le_total := fun x y => by
          by_cases e : x = y
          · exact Or.inl (Or.inl e)
          · exact (s.total pq e).imp Or.inr Or.inr
        toDecidableLE := Classical.decRel _ }
    exact ⟨o, fun x y z => s.betw pq, fun x => ⟨s.open_after pq x, s.open_before pq x⟩⟩
  · push_neg at h
    let o : LinearOrder K :=
      { le := fun _ _ => True, lt := fun _ _ => False
        le_refl := fun _ => trivial, le_trans := fun _ _ _ _ _ => trivial
        lt_iff_le_not_ge := fun _ _ => by simp
        le_antisymm := fun x y _ _ => h x y
        le_total := fun _ _ => Or.inl trivial
        toDecidableLE := Classical.decRel _ }
    refine ⟨o, fun x y z => ⟨fun m => absurd (h x y) (s.ne_left m), ?_⟩, fun x => ⟨isOpen_empty, isOpen_empty⟩⟩
    rintro (⟨a, _⟩ | ⟨a, _⟩) <;> exact a.elim

end Steady

/-! ## Dials that are not lines -/

/-- **No single reading separates before from after, so there is no rule.**
    If the dial stays in one piece whichever reading is removed, no steady
    rule exists for three readings or more. This covers a circle, a plane
    and every surface without boundary. -/
theorem no_rule {x y z : K} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (whole : ∀ w : K, IsPreconnected ({w}ᶜ : Set K)) : ¬ Steady (· ≠ ·) M := by
  intro s
  have none : ∀ a b c : K, ¬ M a b c := by
    intro a b c m
    obtain ⟨w, _, h1, h2⟩ := whole b _ _ (s.open_far a b) (s.open_near (s.ne_left m))
      (fun w hw => by
        by_cases h : M a b w
        · exact Or.inl h
        · exact Or.inr ⟨fun e => hw e.symm, h⟩)
      ⟨c, (s.ne_right m).symm, m⟩ ⟨a, s.ne_left m, (s.ne_left m).symm, fun h => s.ne_ends h rfl⟩
    exact h2.2 h1
  rcases s.some xy yz xz with h | h | h
  · exact none _ _ _ h
  · exact none _ _ _ h
  · exact none _ _ _ h

/-- A plane stays in one piece when a point is removed. -/
theorem plane_whole (w : ℝ × ℝ) : IsPreconnected ({w}ᶜ : Set (ℝ × ℝ)) := by
  have l : IsPreconnected ({p : ℝ × ℝ | p.1 < w.1}) :=
    (convex_halfSpace_lt (f := fun p : ℝ × ℝ => p.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _).isPreconnected
  have r : IsPreconnected ({p : ℝ × ℝ | w.1 < p.1}) :=
    (convex_halfSpace_gt (f := fun p : ℝ × ℝ => p.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _).isPreconnected
  have d : IsPreconnected ({p : ℝ × ℝ | p.2 < w.2}) :=
    (convex_halfSpace_lt (f := fun p : ℝ × ℝ => p.2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _).isPreconnected
  have u : IsPreconnected ({p : ℝ × ℝ | w.2 < p.2}) :=
    (convex_halfSpace_gt (f := fun p : ℝ × ℝ => p.2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _).isPreconnected
  have one := l.union (w.1 - 1, w.2 - 1) (by simp) (by simp) d
  have two := one.union (w.1 + 1, w.2 - 1) (by simp) (by simp) r
  have three := two.union (w.1 + 1, w.2 + 1) (by simp) (by simp) u
  convert three using 1
  ext p
  simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_setOf_eq, Prod.ext_iff, not_and_or]
  constructor
  · rintro (h | h)
    · rcases lt_or_gt_of_ne h with h | h <;> tauto
    · rcases lt_or_gt_of_ne h with h | h <;> tauto
  · rintro (((h | h) | h) | h)
    · exact Or.inl h.ne
    · exact Or.inr h.ne
    · exact Or.inl h.ne'
    · exact Or.inr h.ne'

/-- A steady rule can be read along any continuous family of readings that
    can be told apart. -/
theorem Steady.pull {J : Type*} [TopologicalSpace J] {D : K → K → Prop} (s : Steady D M)
    (e : J → K) (cont : Continuous e) (D' : ∀ i j, D (e i) (e j) ↔ i ≠ j) :
    Steady (· ≠ ·) (fun i j k => M (e i) (e j) (e k)) where
  symm := s.symm
  apart := fun h => ⟨(D' _ _).mp (s.apart h).1, (D' _ _).mp (s.apart h).2⟩
  some := fun a b c => s.some ((D' _ _).mpr a) ((D' _ _).mpr b) ((D' _ _).mpr c)
  only := s.only
  yes := s.yes.preimage (f := fun p : J × J × J => (e p.1, e p.2.1, e p.2.2)) (by fun_prop)
  no := by
    have := s.no.preimage (f := fun p : J × J × J => (e p.1, e p.2.1, e p.2.2)) (by fun_prop)
    simpa only [preimage_setOf_eq, D'] using this

/-- **A sheet of readings has no order.** If two numbers are needed to say
    where a reading is, no steady rule finds a middle for every three. -/
theorem no_sheet {D : K → K → Prop} (e : ℝ × ℝ → K) (cont : Continuous e)
    (D' : ∀ i j, D (e i) (e j) ↔ i ≠ j) : ¬ Steady D M := fun s =>
  no_rule (x := ((0, 0) : ℝ × ℝ)) (y := (1, 0)) (z := (0, 1)) (by simp) (by simp) (by simp)
    plane_whole (s.pull e cont D')

/-- **Which of two is later settles the whole order.** Suppose a rule says
    which of any two readings is later, and a small change does not alter
    the answer. Then later than is transitive, without being asked to be. -/
theorem later [PreconnectedSpace K] (R : K → K → Prop) (none : ∀ x, ¬ R x x)
    (total : ∀ x y, x ≠ y → R x y ∨ R y x) (one : ∀ x y, R x y → ¬ R y x)
    (up : ∀ x, IsOpen {y | R x y}) (down : ∀ x, IsOpen {y | R y x}) {x y z : K}
    (xy : R x y) (yz : R y z) : R x z := by
  refine Steady.carry (y := y) (P := {w | R y w}) (Q := {w | R w y}) (A := {w | R x w})
    (B := {w | R w x}) (up y) (down y) (up x) (down x) (none y)
    (fun w hw => total y w hw.symm) (fun w h => one y w h) xy (fun w h => total x w ?_)
    (fun w _ h => one x w h) z yz
  rintro rfl
  exact one _ _ h xy

#print axioms of_difference
#print axioms Steady.carry
#print axioms Steady.leg
#print axioms Steady.tripod
#print axioms Steady.sides
#print axioms Steady.chain
#print axioms Steady.betw
#print axioms Steady.route
#print axioms Steady.unique
#print axioms Steady.line
#print axioms no_rule
#print axioms plane_whole
#print axioms no_sheet
#print axioms later
end Line
