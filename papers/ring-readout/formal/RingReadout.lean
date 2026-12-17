import Std

/-!
Finite algebra and graph lemmas for the ring readout draft.

The bridge from an optimal quantum receiver to the scalar corner data in
`Calibrated` is a paper argument. This file starts with these relations.
-/
namespace RingReadout
open Lean.Grind

section Scalars
variable {A : Type} [CommSemiring A]

local instance : Std.Commutative (α := A) (· * ·) := ⟨CommSemiring.mul_comm⟩
local instance : Std.Associative (α := A) (· * ·) := ⟨Semiring.mul_assoc⟩

/-- A calibrated row with nonzero central amplitude. In the intended
    application, the scalars are complex and scale is the positive √2.
    We only need right cancellation at c and scale different from 2. -/
structure Row (A : Type) [CommSemiring A] where
  w0 : A
  w1 : A
  c : A
  scale : A
  cancel : ∀ x y : A, x * c = y * c → x = y
  normalized : w0 + w1 = scale * c
  unequal : scale ≠ 1 + 1

/-- For two varied bits, group each local factor by a bit it misses. -/
def Square (w c : A) : Prop :=
  ∃ f g : Bool → A,
    f false * g false = w ∧ f true * g false = c ∧
    f false * g true = c ∧ f true * g true = c

/-- For three varied bits, f misses the third, g the second, h the first. -/
def corner (f g h : Bool → Bool → A) (i j k : Bool) : A :=
  f i j * g i k * h j k

def Cube (w c : A) : Prop :=
  ∃ f g h : Bool → Bool → A,
    corner f g h false false false = w ∧
    corner f g h true  false false = c ∧
    corner f g h false true  false = c ∧
    corner f g h false false true  = c ∧
    corner f g h true  true  false = c ∧
    corner f g h true  false true  = c ∧
    corner f g h false true  true  = c ∧
    corner f g h true  true  true  = c

theorem square_parity (f g : Bool → A) :
    (f false * g false) * (f true * g true) =
    (f true * g false) * (f false * g true) := by
  ac_rfl

theorem cube_parity (f g h : Bool → Bool → A) :
    corner f g h false false false * corner f g h true true false *
      corner f g h true false true * corner f g h false true true =
    corner f g h true false false * corner f g h false true false *
      corner f g h false false true * corner f g h true true true := by
  unfold corner
  ac_rfl

theorem square_corner (r : Row A) {w : A} (s : Square w r.c) : w = r.c := by
  obtain ⟨f, g, h00, h10, h01, h11⟩ := s
  have p := square_parity f g
  rw [h00, h10, h01, h11] at p
  exact r.cancel _ _ p

theorem cube_corner (r : Row A) {w : A} (s : Cube w r.c) : w = r.c := by
  obtain ⟨f, g, h, h0, h1, h2, h3, h4, h5, h6, h7⟩ := s
  have p := cube_parity f g h
  rw [h0, h1, h2, h3, h4, h5, h6, h7] at p
  exact r.cancel _ _ (r.cancel _ _ (r.cancel _ _ p))

theorem incompatible (r : Row A) (a : r.w0 = r.c) (b : r.w1 = r.c) : False := by
  have h := r.normalized
  rw [a, b] at h
  apply r.unequal
  apply r.cancel
  rw [Semiring.right_distrib, Semiring.one_mul, h]

theorem no_square (r : Row A) (a : Square r.w0 r.c) (b : Square r.w1 r.c) : False :=
  incompatible r (square_corner r a) (square_corner r b)

theorem no_cube (r : Row A) (a : Cube r.w0 r.c) (b : Cube r.w1 r.c) : False :=
  incompatible r (cube_corner r a) (cube_corner r b)

end Scalars

/-- The two group names on the endpoints of one sensing edge may coincide. -/
abbrev Label := Nat × Nat

def touches (x : Nat) (e : Label) : Prop := e.1 = x ∨ e.2 = x

def covers (x : Nat) (es : List Label) : Prop := ∀ e ∈ es, touches x e

/-- Any two or three distinct labels have a common group. -/
structure Intersections (es : List Label) : Prop where
  pair : ∀ e ∈ es, ∀ f ∈ es, e ≠ f →
    ∃ x, touches x e ∧ touches x f
  triple : ∀ e ∈ es, ∀ f ∈ es, ∀ g ∈ es, e ≠ f → e ≠ g → f ≠ g →
    ∃ x, touches x e ∧ touches x f ∧ touches x g

/-- The two- and three-edge hypotheses are for proper subsets of the ring.
    N ≥ 4 makes every such subset proper. Only one active row per witness
    is needed. Different witnesses may use different calibrations. -/
structure Calibrated (A : Type) [CommSemiring A] (es : List Label) : Prop where
  pair : ∀ e ∈ es, ∀ f ∈ es, e ≠ f →
    (¬ ∃ x, touches x e ∧ touches x f) →
    ∃ r : Row A, Square r.w0 r.c ∧ Square r.w1 r.c
  triple : ∀ e ∈ es, ∀ f ∈ es, ∀ g ∈ es, e ≠ f → e ≠ g → f ≠ g →
    (¬ ∃ x, touches x e ∧ touches x f ∧ touches x g) →
    ∃ r : Row A, Cube r.w0 r.c ∧ Cube r.w1 r.c

theorem intersections {A : Type} [CommSemiring A] {es : List Label}
    (h : Calibrated A es) : Intersections es := by
  constructor
  · intro e he f hf ne
    apply Classical.byContradiction
    intro miss
    obtain ⟨r, a, b⟩ := h.pair e he f hf ne miss
    exact no_square r a b
  · intro e he f hf g hg ef eg fg
    apply Classical.byContradiction
    intro miss
    obtain ⟨r, a, b⟩ := h.triple e he f hf g hg ef eg fg miss
    exact no_cube r a b

/-- Pick an edge with groups a,b. If neither covers, take one edge missing
    a and one missing b. They can be the same edge. -/
theorem common_group {es : List Label} (h : Intersections es) :
    ∃ x, covers x es := by
  classical
  cases es with
  | nil => exact ⟨0, by simp [covers]⟩
  | cons e rest =>
    let es := e :: rest
    have he : e ∈ es := List.mem_cons_self
    by_cases a : covers e.1 es
    · exact ⟨_, a⟩
    by_cases b : covers e.2 es
    · exact ⟨_, b⟩
    unfold covers at a b
    simp only [Classical.not_forall] at a b
    obtain ⟨f, hf, mf⟩ := a
    obtain ⟨g, hg, mg⟩ := b
    have ef : e ≠ f := by
      intro eq
      exact mf (eq ▸ Or.inl rfl)
    have eg : e ≠ g := by
      intro eq
      exact mg (eq ▸ Or.inr rfl)
    have three : ∃ x, touches x e ∧ touches x f ∧ touches x g := by
      by_cases fg : f = g
      · obtain ⟨x, xe, xf⟩ := h.pair e he f hf ef
        exact ⟨x, xe, xf, fg ▸ xf⟩
      · exact h.triple e he f hf g hg ef eg fg
    obtain ⟨x, xe, xf, xg⟩ := three
    cases xe with
    | inl ax => exact (mf (ax.symm ▸ xf)).elim
    | inr bx => exact (mg (bx.symm ▸ xg)).elim

/-- A station list in cyclic order, read as consecutive group labels. -/
def cycleEdges : List Nat → List Label
  | [] => []
  | a :: t => (a :: t).zip (t ++ [a])

theorem endpoints (x : Nat) (s t : List Nat)
    (h : covers x (s.zip t)) : (s.zip t).length ≤ s.count x + t.count x := by
  induction s generalizing t with
  | nil => simp
  | cons a s ih =>
    cases t with
    | nil => simp
    | cons b t =>
      rw [List.zip_cons_cons] at h ⊢
      have here := h (a, b) List.mem_cons_self
      have later : covers x (s.zip t) := fun e he => h e (List.mem_cons_of_mem _ he)
      have step := ih t later
      rw [List.length_cons, List.count_cons, List.count_cons]
      rcases here with ha | hb
      · change a = x at ha
        simp only [ha, BEq.rfl, if_true]
        omega
      · change b = x at hb
        simp only [hb, BEq.rfl, if_true]
        omega

theorem cover_size {x : Nat} {s : List Nat}
    (h : covers x (cycleEdges s)) : (s.length + 1) / 2 ≤ s.count x := by
  cases s with
  | nil => simp
  | cons a t =>
    have e := endpoints x (a :: t) (t ++ [a]) h
    simp only [List.length_zip, List.length_cons, List.length_append, List.length_nil,
      Nat.zero_add, Nat.min_self, List.count_append, List.count_nil,
      List.count_cons] at e ⊢
    omega

/-- One supplementary link joins two groups by renaming all stations of
    the first group. Redundant merges are allowed. -/
def rename (a b z : Nat) : Nat := if z = a then b else z

inductive Merges (n : Nat) : Nat → List Nat → Prop
  | start : Merges n 0 (List.range n)
  | join {r : Nat} {s : List Nat} (a b : Nat) (before : Merges n r s) :
      Merges n (r + 1) (s.map (rename a b))

theorem merge_length {n r : Nat} {s : List Nat} (h : Merges n r s) :
    s.length = n := by
  induction h with
  | start => exact List.length_range
  | join a b before ih => rw [List.length_map, ih]

theorem count_insert (a : Nat) (t s : List Nat) :
    s.countP (a :: t).contains ≤ s.count a + s.countP t.contains := by
  induction s with
  | nil => simp
  | cons b s ih =>
    simp only [List.countP_cons, List.count_cons, List.contains_cons]
    cases b == a <;> cases t.contains b <;> simp <;> omega

theorem initial_bound {s : List Nat} (h : s.Nodup) (t : List Nat) :
    s.countP t.contains ≤ t.length := by
  induction t with
  | nil => simp
  | cons a t ih =>
    have k := count_insert a t s
    rw [List.Nodup.count h] at k
    rw [List.length_cons]
    split at k <;> omega

/-- Stronger invariant for an arbitrary list of target group names. A
    selected set gains at most one extra preimage name per merge. -/
theorem merge_bound {n r : Nat} {s : List Nat} (h : Merges n r s) (t : List Nat) :
    s.countP t.contains ≤ t.length + r := by
  induction h generalizing t with
  | start => exact initial_bound List.nodup_range t
  | @join r s a b before ih =>
    rw [List.countP_map]
    have mono : s.countP (t.contains ∘ rename a b) ≤ s.countP (a :: t).contains := by
      apply List.countP_mono_left
      intro z _ hz
      simp only [Function.comp_apply, rename, List.contains_iff_mem] at hz ⊢
      by_cases k : z = a
      · exact List.mem_cons.mpr (Or.inl k)
      · rw [if_neg k] at hz
        exact List.mem_cons.mpr (Or.inr hz)
    have next := ih (a :: t)
    rw [List.length_cons] at next
    omega

theorem component_bound {n r : Nat} {s : List Nat} (h : Merges n r s) (x : Nat) :
    s.count x ≤ r + 1 := by
  have k := merge_bound h [x]
  have eq : [x].contains = fun z => z == x := by funext z; simp only [List.contains_cons, List.contains_nil, Bool.or_false]
  rw [eq, List.length_cons, List.length_nil] at k
  rw [List.count_eq_countP]
  omega

/-- Conditional resource lower bound. For natural numbers the ceiling of
    n/2 is (n+1)/2. The physical hypotheses enter through Calibrated. -/
theorem resource_bound {A : Type} [CommSemiring A] {n r : Nat} {s : List Nat}
    (links : Merges n r s) (h : Calibrated A (cycleEdges s)) :
    (n + 1) / 2 - 1 ≤ r := by
  obtain ⟨x, hx⟩ := common_group (intersections h)
  have lower := cover_size hx
  rw [merge_length links] at lower
  have upper := component_bound links x
  omega

/-- For a cover, the obstruction hypotheses are vacuous. This is a
    consistency check on the algebraic hypotheses, not a decoder. -/
theorem calibrated_of_cover {A : Type} [CommSemiring A] {es : List Label} {x : Nat}
    (h : covers x es) : Calibrated A es := by
  constructor
  · intro e he f hf _ miss
    exact (miss ⟨x, h e he, h f hf⟩).elim
  · intro e he f hf g hg _ _ _ miss
    exact (miss ⟨x, h e he, h f hf, h g hg⟩).elim

/-- Merging the opposite stations 2 and 0 gives a cover on four sites. -/
example {A : Type} [CommSemiring A] :
    Merges 4 1 [0, 1, 0, 3] ∧ Calibrated A (cycleEdges [0, 1, 0, 3]) := by
  constructor
  · exact Merges.join 2 0 (Merges.start (n := 4))
  · apply calibrated_of_cover (x := 0)
    simp [covers, cycleEdges, touches]

/-- Keeping four distinct stations violates the necessary relations. -/
example {A : Type} [CommSemiring A] :
    ¬ Calibrated A (cycleEdges (List.range 4)) := by
  intro h
  have k := resource_bound (Merges.start (n := 4)) h
  omega

end RingReadout
#print axioms RingReadout.square_parity
#print axioms RingReadout.cube_parity
#print axioms RingReadout.square_corner
#print axioms RingReadout.cube_corner
#print axioms RingReadout.incompatible
#print axioms RingReadout.no_square
#print axioms RingReadout.no_cube
#print axioms RingReadout.intersections
#print axioms RingReadout.common_group
#print axioms RingReadout.endpoints
#print axioms RingReadout.cover_size
#print axioms RingReadout.merge_length
#print axioms RingReadout.count_insert
#print axioms RingReadout.initial_bound
#print axioms RingReadout.merge_bound
#print axioms RingReadout.component_bound
#print axioms RingReadout.resource_bound
#print axioms RingReadout.calibrated_of_cover
