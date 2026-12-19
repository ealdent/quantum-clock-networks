import Init

/-!
Expansion of a product of noisy OR factors, written in complementary bits.
`A j i` means j is a parent of i. `y i = true` denotes original bit zero.
The complementary probability at i equals rᵢ, plus qᵢ when every parent has
complementary bit true. Setting qᵢ to zero disables its relay.
All equalities hold over any commutative ring. Positivity is not needed.
-/
namespace Expansion

open Lean.Grind

variable {I R : Type} [CommRing R]

def prod : List I → (I → R) → R
  | [], _ => 1
  | i :: is, f => f i * prod is f

theorem prod_congr (w : List I) {f g : I → R} (h : ∀ i ∈ w, f i = g i) :
    prod w f = prod w g := by
  induction w with
  | nil => rfl
  | cons i is ih =>
    rw [prod, prod, h i (List.mem_cons_self ..),
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem prod_mul (w : List I) (f g : I → R) :
    prod w (fun i => f i * g i) = prod w f * prod w g := by
  induction w with
  | nil => simp only [prod]; grind
  | cons i is ih => simp only [prod, ih]; grind

theorem prod_zero (w : List I) (f : I → R) {i : I} (hi : i ∈ w) (hz : f i = 0) :
    prod w f = 0 := by
  induction w with
  | nil => simp at hi
  | cons a w ih =>
    rw [prod]
    rcases List.mem_cons.mp hi with h|h
    · rw [← h, hz]
      grind
    · rw [ih h]
      grind

theorem prod_one (w : List I) : prod w (fun _ => (1 : R)) = 1 := by
  induction w with
  | nil => rfl
  | cons i is ih => rw [prod, ih]; grind

def ind (b : Bool) : R := if b then 1 else 0

theorem prod_ind (w : List I) (f : I → Bool) :
    prod w (fun i => ind (R := R) (f i)) = ind (w.all f) := by
  induction w with
  | nil => rfl
  | cons i is ih =>
    rw [prod, ih, List.all_cons]
    cases f i <;> simp only [ind, Bool.true_and, Bool.false_and, if_true, Bool.false_eq_true,
      if_false] <;> grind

def impliesB (a b : Bool) := if a then b else true

theorem impliesB_iff (a b : Bool) :
    impliesB a b = true ↔ (a = true → b = true) := by cases a <;> simp [impliesB]

def parents (w : List I) (A : I → I → Bool) (t : I → Bool) (j : I) :=
  w.any (fun i => t i && A j i)

def quiet (w : List I) (A : I → I → Bool) (y : I → Bool) (i : I) :=
  w.all (fun j => impliesB (A j i) (y j))

/-- Each selected factor requires all its parents. Regrouping by parent
    keeps one requirement per bit, even for shared parents. -/
theorem regroup (w : List I) (A : I → I → Bool) (t y : I → Bool) :
    w.all (fun i => impliesB (t i) (quiet w A y i)) =
    w.all (fun j => impliesB (parents w A t j) (y j)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, impliesB_iff, quiet, parents, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro h j hj ⟨i,hi,ht,hA⟩
    exact h i hi ht j hj hA
  · intro h i hi ht j hj hA
    exact h j hj ⟨i,hi,ht,hA⟩

variable [DecidableEq I]

def put (y : I → Bool) (i : I) (b : Bool) : I → Bool :=
  fun j => if j = i then b else y j

/-- Sum over binary assignments, setting all unused coordinates to false. -/
def bits : List I → ((I → Bool) → R) → R
  | [], F => F (fun _ => false)
  | i :: is, F => bits is (fun y => F (put y i false)) +
                   bits is (fun y => F (put y i true))

theorem bits_add (w : List I) (F G : (I → Bool) → R) :
    bits w (fun y => F y + G y) = bits w F + bits w G := by
  induction w generalizing F G with
  | nil => rfl
  | cons i is ih =>
    simp only [bits]
    rw [ih (fun y => F (put y i false)) (fun y => G (put y i false)),
        ih (fun y => F (put y i true)) (fun y => G (put y i true))]
    grind

theorem bits_scale (w : List I) (c : R) (F : (I → Bool) → R) :
    bits w (fun y => c * F y) = c * bits w F := by
  induction w generalizing F with
  | nil => rfl
  | cons i is ih =>
    simp only [bits]
    rw [ih (fun y => F (put y i false)), ih (fun y => F (put y i true))]
    grind

theorem bits_swap (w v : List I) (F : (I → Bool) → (I → Bool) → R) :
    bits w (fun y => bits v (fun t => F y t)) =
    bits v (fun t => bits w (fun y => F y t)) := by
  induction w generalizing F with
  | nil => rfl
  | cons i is ih =>
    simp only [bits]
    rw [ih (fun y t => F (put y i false) t), ih (fun y t => F (put y i true) t)]
    exact (bits_add v _ _).symm

theorem bits_factor (w : List I) (nd : w.Nodup) (f : I → Bool → R) :
    bits w (fun y => prod w (fun i => f i (y i))) =
    prod w (fun i => f i false + f i true) := by
  induction w with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have h (b : Bool) :
        bits is (fun y => prod (i::is) (fun j => f j (put y i b j))) =
        f i b * prod is (fun j => f j false + f j true) := by
      rw [← ih tail, ← bits_scale]
      apply congrArg (bits is)
      funext y
      rw [prod]
      have head : put y i b i = b := by simp [put]
      rw [head]
      apply congrArg (fun z => f i b * z)
      apply prod_congr
      intro j hj
      have ne : j ≠ i := fun e => fresh (e ▸ hj)
      simp [put, ne]
    rw [bits, h false, h true, prod]
    grind

def bern (r : R) (y : Bool) : R := if y then r else 1-r

def raw (r q : R) (t y : Bool) : R :=
  if t then q * (if y then 1 else -1) else bern r y

def signedTerm (r q : R) (t p y : Bool) : R := raw r q t y * ind (impliesB p y)

def collapsed (r q : R) (t p : Bool) : R :=
  if t then (if p then q else 0) else (if p then r else 1)

theorem local_sum (r q : R) (t p : Bool) :
    signedTerm r q t p false + signedTerm r q t p true = collapsed r q t p := by
  cases t <;> cases p <;> simp [signedTerm, raw, bern, ind, impliesB, collapsed] <;> grind

theorem sum_fixed_set (w : List I) (nd : w.Nodup) (r q : I → R) (t p : I → Bool) :
    bits w (fun y => prod w (fun i => signedTerm (r i) (q i) (t i) (p i) (y i))) =
    prod w (fun i => collapsed (r i) (q i) (t i) (p i)) := by
  rw [bits_factor w nd (fun i b => signedTerm (r i) (q i) (t i) (p i) b)]
  exact prod_congr w (fun i _ => local_sum _ _ _ _)

def branch (r q : R) (z y t : Bool) : R :=
  raw r q t y * ind (impliesB t z)

theorem split_factor (r q : R) (z y : Bool) :
    bern (r + if z then q else 0) y = branch r q z y false + branch r q z y true := by
  cases z <;> cases y <;> simp [branch, raw, bern, ind, impliesB] <;> grind

omit [DecidableEq I] in
theorem regroup_prod (w : List I) (A : I → I → Bool) (r q : I → R) (y t : I → Bool) :
    prod w (fun i => branch (r i) (q i) (quiet w A y i) (y i) (t i)) =
    prod w (fun i => signedTerm (r i) (q i) (t i) (parents w A t i) (y i)) := by
  unfold branch signedTerm
  rw [prod_mul w (fun i => raw (r i) (q i) (t i) (y i))
        (fun i => ind (impliesB (t i) (quiet w A y i))),
      prod_mul w (fun i => raw (r i) (q i) (t i) (y i))
        (fun i => ind (impliesB (parents w A t i) (y i))),
      prod_ind w (fun i => impliesB (t i) (quiet w A y i)),
      prod_ind w (fun i => impliesB (parents w A t i) (y i)), regroup]

def partition (w : List I) (A : I → I → Bool) (r q : I → R) : R :=
  bits w (fun y => prod w (fun i => bern (r i + if quiet w A y i then q i else 0) (y i)))

def weight (w : List I) (A : I → I → Bool) (r q : I → R) (t : I → Bool) : R :=
  prod w (fun i => collapsed (r i) (q i) (t i) (parents w A t i))

/-- Full signed expansion, including shared parents and cyclic graphs. -/
theorem expansion (w : List I) (nd : w.Nodup) (A : I → I → Bool) (r q : I → R) :
    partition w A r q = bits w (weight w A r q) := by
  let F := fun (y t : I → Bool) =>
    prod w (fun i => branch (r i) (q i) (quiet w A y i) (y i) (t i))
  calc
    partition w A r q = bits w (fun y => bits w (fun t => F y t)) := by
      apply congrArg (bits w)
      funext y
      unfold F
      rw [bits_factor w nd (fun i b => branch (r i) (q i) (quiet w A y i) (y i) b)]
      exact prod_congr w (fun i _ => split_factor _ _ _ _)
    _ = bits w (fun t => bits w (fun y => F y t)) := bits_swap w w F
    _ = bits w (weight w A r q) := by
      apply congrArg (bits w)
      funext t
      unfold F weight
      simp only [regroup_prod, sum_fixed_set w nd]

omit [DecidableEq I] in
theorem lost_term (w : List I) (A : I → I → Bool) (r q : I → R) (t : I → Bool)
    {i : I} (hi : i ∈ w) (sel : t i = true) (sink : parents w A t i = false) :
    weight w A r q t = 0 := by
  apply prod_zero w _ hi
  simp [collapsed, sel, sink]

omit [DecidableEq I] in
theorem empty_term (w : List I) (A : I → I → Bool) (r q : I → R) (t : I → Bool)
    (h : ∀ i ∈ w, t i = false) : weight w A r q t = 1 := by
  rw [← prod_one w]
  apply prod_congr
  intro i hi
  have no : parents w A t i = false := by
    apply List.any_eq_false.mpr
    intro j hj
    simp [h j hj]
  simp [collapsed, no, h i hi]

omit [DecidableEq I] in
theorem disabled_term (w : List I) (A : I → I → Bool) (r q : I → R) (t : I → Bool)
    {i : I} (hi : i ∈ w) (sel : t i = true) (dead : q i = 0) :
    weight w A r q t = 0 := by
  apply prod_zero w _ hi
  simp [collapsed, sel, dead]

/-- Every nonempty selection has a sink or contains a disabled site.
    Equivalently, the active subgraph has the sink-removal property. -/
def Sinks (w : List I) (A : I → I → Bool) (q : I → R) : Prop :=
  ∀ t : I → Bool, (∃ i ∈ w, t i = true) →
    ∃ i ∈ w, t i = true ∧ (parents w A t i = false ∨ q i = 0)

theorem normalized (w : List I) (nd : w.Nodup)
    (A : I → I → Bool) (r q : I → R) (dag : Sinks w A q) :
    partition w A r q = 1 := by
  let delta : I → Bool → R := fun _ b => if b then 0 else 1
  have eq : weight w A r q = fun t => prod w (fun i => delta i (t i)) := by
    funext t
    by_cases nonempty : ∃ i ∈ w, t i = true
    · obtain ⟨i, hi, sel, why⟩ := dag t nonempty
      have hz := prod_zero w (fun i => delta i (t i)) hi (by simp [delta, sel])
      rw [hz]
      rcases why with h|h
      · exact lost_term w A r q t hi sel h
      · exact disabled_term w A r q t hi sel h
    · have off : ∀ i ∈ w, t i = false :=
        fun i hi => Bool.eq_false_iff.mpr (fun h => nonempty ⟨i,hi,h⟩)
      rw [empty_term w A r q t off, ← prod_one w]
      exact prod_congr w (fun i hi => by simp [delta, off i hi])
  rw [expansion w nd, eq, bits_factor w nd delta]
  have h : (fun i => delta i false + delta i true) = (fun _ => (1 : R)) := by
    funext i
    change (1 : R) + 0 = 1
    grind
  rw [h, prod_one]

def baseline (w : List I) (t : I → Bool) : R :=
  prod w (fun i => if t i then 0 else 1)

theorem baseline_sum (w : List I) (nd : w.Nodup) :
    bits w (baseline w) = (1 : R) := by
  unfold baseline
  rw [bits_factor w nd (fun _ b => if b then (0 : R) else 1)]
  have h : (1 : R) + 0 = 1 := by grind
  change prod w (fun _ => (1 : R) + 0) = 1
  simp only [h, prod_one]

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem bits_le (w : List I) (F G : (I → Bool) → R) (h : ∀ t, F t ≤ G t) :
    bits w F ≤ bits w G := by
  induction w generalizing F G with
  | nil => exact h _
  | cons i w ih =>
    have a := ih (fun t => F (put t i false)) (fun t => G (put t i false)) (fun _ => h _)
    have b := ih (fun t => F (put t i true)) (fun t => G (put t i true)) (fun _ => h _)
    rw [bits, bits]
    grind

theorem bits_lt (w : List I) (F G : (I → Bool) → R) (h : ∀ t, F t ≤ G t)
    (t : I → Bool) (strict : ∀ u, (∀ i ∈ w, u i = t i) → F u < G u) :
    bits w F < bits w G := by
  induction w generalizing F G with
  | nil => exact strict _ (by simp)
  | cons i w ih =>
    have a (b : Bool) := bits_le w (fun u => F (put u i b)) (fun u => G (put u i b))
      (fun _ => h _)
    have b := ih (fun u => F (put u i (t i))) (fun u => G (put u i (t i)))
      (fun _ => h _) (by
        intro u hu
        apply strict
        intro j hj
        by_cases he : j = i
        · simp [put, he]
        · have mem := (List.mem_cons.mp hj).resolve_left he
          simp [put, he, hu j mem])
    rw [bits, bits]
    cases he : t i
    · rw [he] at b
      have c := a true
      grind
    · rw [he] at b
      have c := a false
      grind

omit [DecidableEq I] in
theorem prod_nonneg (w : List I) (f : I → R) (h : ∀ i ∈ w, 0 ≤ f i) :
    0 ≤ prod w f := by
  induction w with
  | nil => exact OrderedRing.zero_le_one
  | cons i w ih =>
    rw [prod]
    exact OrderedRing.mul_nonneg (h _ (List.mem_cons_self ..))
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

omit [DecidableEq I] [Std.LawfulOrderLT R] in
theorem prod_pos (w : List I) (f : I → R) (h : ∀ i ∈ w, 0 < f i) :
    0 < prod w f := by
  induction w with
  | nil => exact OrderedRing.zero_lt_one
  | cons i w ih =>
    rw [prod]
    exact OrderedRing.mul_pos (h _ (List.mem_cons_self ..))
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

omit [DecidableEq I] in
theorem lower (w : List I) (A : I → I → Bool) (r q : I → R)
    (hr : ∀ i ∈ w, 0 ≤ r i) (hq : ∀ i ∈ w, 0 ≤ q i) (t : I → Bool) :
    baseline w t ≤ weight w A r q t := by
  by_cases nonempty : ∃ i ∈ w, t i = true
  · obtain ⟨i,hi,sel⟩ := nonempty
    have hz : baseline w t = (0 : R) := prod_zero w _ hi (by simp [sel])
    rw [hz]
    apply prod_nonneg
    intro j hj
    have rj := hr j hj
    have qj := hq j hj
    have one : (0 : R) ≤ 1 := OrderedRing.zero_le_one
    unfold collapsed
    grind
  · have off : ∀ i ∈ w, t i = false :=
      fun i hi => Bool.eq_false_iff.mpr (fun h => nonempty ⟨i,hi,h⟩)
    have hz : baseline w t = (1 : R) := by
      rw [← prod_one w]
      exact prod_congr w (fun i hi => by simp [off i hi])
    rw [empty_term w A r q t off, hz]
    grind

theorem excess (w : List I) (nd : w.Nodup) (A : I → I → Bool) (r q : I → R)
    (hr : ∀ i ∈ w, 0 < r i) (hq : ∀ i ∈ w, 0 ≤ q i)
    (cyc : ¬ Sinks w A q) : 1 < partition w A r q := by
  have fail : ∃ t : I → Bool, (∃ i ∈ w, t i = true) ∧
      ¬ (∃ i ∈ w, t i = true ∧ (parents w A t i = false ∨ q i = 0)) := by
    apply Classical.byContradiction
    intro h
    apply cyc
    intro t ht
    exact Classical.byContradiction (fun hn => h ⟨t,ht,hn⟩)
  obtain ⟨t, ⟨i,hi,sel⟩, no⟩ := fail
  rw [expansion w nd, ← baseline_sum w nd]
  apply bits_lt w _ _ (lower w A r q (fun j hj => Preorder.le_of_lt (hr j hj)) hq) t
  intro u hu
  have hz : baseline w u = (0 : R) := prod_zero w _ hi (by simp [hu i hi, sel])
  rw [hz]
  apply prod_pos
  intro j hj
  have rj := hr j hj
  have one : (0 : R) < 1 := OrderedRing.zero_lt_one
  by_cases active : t j = true
  · have live : q j ≠ 0 := fun e => no ⟨j,hj,active,Or.inr e⟩
    have parent : parents w A t j = true := by
      cases he : parents w A t j
      · exact False.elim (no ⟨j,hj,active,Or.inl he⟩)
      · rfl
    have parent' : parents w A u j = true := by
      obtain ⟨k,hk,hk'⟩ := List.any_eq_true.mp parent
      exact List.any_eq_true.mpr ⟨k,hk,by simpa only [hu k hk] using hk'⟩
    simp only [collapsed, hu j hj, active, parent', if_true]
    have qj := hq j hj
    grind
  · simp only [collapsed, hu j hj, active]
    grind

theorem normalized_iff (w : List I) (nd : w.Nodup) (A : I → I → Bool) (r q : I → R)
    (hr : ∀ i ∈ w, 0 < r i) (hq : ∀ i ∈ w, 0 ≤ q i) :
    partition w A r q = 1 ↔ Sinks w A q := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro cyc
    have bad := excess w nd A r q hr hq cyc
    grind
  · exact normalized w nd A r q

end Expansion
