import Init
/-!
Mask tests for a common constraint. S can be an amplitude space.
A touched label is a selected outcome on a site met by the constraint.
The proof uses commuting masks, e.g. one outcome per site or mutually
orthogonal options on the same site. The second part uses binary readout
and scalar-valued energy functionals. No finite-dimensional analysis is
assumed or performed here.
-/
namespace Locality

variable {S E A : Type}

def many (Q : E → S → S) (z : S) : List E → S
  | [] => z
  | a :: es => Q a (many Q z es)

theorem pass (Q : E → S → S) (f : S → S) (z : S) (es : List E)
    (comm : ∀ e ∈ es, ∀ t, f (Q e t) = Q e (f t)) :
    f (many Q z es) = many Q (f z) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [many]
    rw [comm e (by simp), ih (fun a ha => comm a (by simp [ha]))]

theorem split (Q : E → S → S) (touch : E → Bool)
    (compat : ∀ a b t, Q a (Q b t) = Q b (Q a t)) (z : S) (es : List E) :
    many Q z es =
    many Q (many Q z (es.filter touch)) (es.filter (fun e => !touch e)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases ht : touch e <;> simp only [List.filter_cons, ht, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, if_false, if_true, many, ih]
    exact pass Q (Q e) _ _ (fun a _ t => compat e a t)

/-- One test per constraint and projected local assignment suffices,
even for a coherent state shared with untouched factors. -/
theorem joint (Q : E → S → S) (H : A → S → S) (touch : A → E → Bool)
    (compat : ∀ a b t, Q a (Q b t) = Q b (Q a t)) (z zero : S) (es : List E)
    (off : ∀ a e, touch a e = false → ∀ t, H a (Q e t) = Q e (H a t))
    (hom : ∀ e, Q e zero = zero)
    (localTest : ∀ a, H a (many Q z (es.filter (touch a))) = zero) :
    ∀ a, H a (many Q z es) = zero := by
  intro a
  rw [split Q (touch a) compat, pass Q (H a) _ _ (by
    intro e he
    exact off a e (by simpa using (List.mem_filter.mp he).2)), localTest a]
  generalize es.filter (fun e => !touch a e) = l
  induction l with
  | nil => rfl
  | cons e l ih => rw [many, ih, hom]

/-- A complete local setting mask guarantees each new pin separately.
`pins e` tests the selected constraint at this particular site. -/
theorem new_pins (Q : E → S → S) (pins : E → S → Prop)
    (compat : ∀ a b t, Q a (Q b t) = Q b (Q a t))
    (hit : ∀ a z, pins a (Q a z)) (z : S) (es : List E) :
    ∀ a ∈ es, pins a (many Q z es) := by
  induction es generalizing z with
  | nil => simp
  | cons e es ih =>
    intro a ha
    rcases List.mem_cons.mp ha with eq | h
    · subst a; exact hit _ _
    · rw [many, pass Q (Q e) _ es (fun b _ t => compat e b t)]
      exact ih (Q e z) a h

/-- The unique normalized solution is represented by its unnormalised ray.
`ray` can also normalize into density operators. -/
theorem replacement {Y : Type} (Q : E → S → S) (H : A → S → S)
    (touch : A → E → Bool) (pins : E → S → Prop)
    (compat : ∀ a b t, Q a (Q b t) = Q b (Q a t)) (z zero : S) (es : List E)
    (off : ∀ a e, touch a e = false → ∀ t, H a (Q e t) = Q e (H a t))
    (hom : ∀ e, Q e zero = zero)
    (localTest : ∀ a, H a (many Q z (es.filter (touch a))) = zero)
    (hit : ∀ a w, pins a (Q a w))
    (live : many Q z es ≠ zero)
    (ray : S → Y) (forced : Y)
    (unique : ∀ t, t ≠ zero → (∀ a, H a t = zero) →
      (∀ e ∈ es, pins e t) → ray t = forced) :
    ray (many Q z es) = forced :=
  unique _ live (joint Q H touch compat z zero es off hom localTest)
    (new_pins Q pins compat hit z es)

open Lean.Grind
variable {R : Type} [CommRing R]

/-- Summing a functional on unnormalised masked vectors over binary strings. -/
def dephase (Q : E → Bool → S → S) (f : S → R) (e : E) (z : S) : R :=
  f (Q e false z) + f (Q e true z)

def cost (Q : E → Bool → S → S) (f : S → R) : List E → S → R
  | [] => f
  | e :: es => dephase Q (cost Q f es) e

theorem off_pass (Q : E → Bool → S → S) (f : S → R)
    (comm : ∀ e a j b z, Q e a (Q j b z) = Q j b (Q e a z))
    (e : E) (off : ∀ z, dephase Q f e z = f z)
    (es : List E) (z : S) :
    dephase Q (cost Q f es) e z = cost Q f es z := by
  induction es generalizing z with
  | nil => exact off z
  | cons j es ih =>
    have h := ih (Q j true z)
    have g := ih (Q j false z)
    simp only [cost, dephase] at h g ⊢
    rw [comm j false e false, comm j true e false, comm j false e true,
        comm j true e true]
    grind

theorem local_energy (Q : E → Bool → S → S) (f : S → R)
    (comm : ∀ e a j b z, Q e a (Q j b z) = Q j b (Q e a z))
    (touch : E → Bool)
    (off : ∀ e, touch e = false → ∀ z, dephase Q f e z = f z)
    (es : List E) : cost Q f es = cost Q f (es.filter touch) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [cost, ih]
    cases ht : touch e
    · simp only [List.filter_cons, ht, Bool.false_eq_true, if_false]
      exact funext (off_pass Q f comm e (off e ht) _)
    · simp only [List.filter_cons, ht, if_true, cost]

theorem cost_add (Q : E → Bool → S → S) (f g : S → R)
    (es : List E) (z : S) :
    cost Q (fun t => f t + g t) es z = cost Q f es z + cost Q g es z := by
  induction es generalizing z with
  | nil => rfl
  | cons e es ih => simp only [cost, dephase, ih]; grind

def sum (f : A → S → R) : List A → S → R
  | [], _ => 0
  | a :: as, z => f a z + sum f as z

theorem local_total (Q : E → Bool → S → S) (f : A → S → R)
    (comm : ∀ e a j b z, Q e a (Q j b z) = Q j b (Q e a z))
    (touch : A → E → Bool)
    (off : ∀ a e, touch a e = false → ∀ z, dephase Q (f a) e z = f a z)
    (es : List E) (terms : List A) (z : S) :
    cost Q (sum f terms) es z =
      sum (fun a => cost Q (f a) (es.filter (touch a))) terms z := by
  induction terms with
  | nil =>
    induction es generalizing z with
    | nil => rfl
    | cons e es ih => rw [cost, dephase, ih, ih]; simp only [sum]; grind
  | cons a rest ih =>
    change cost Q (fun t => f a t + sum f rest t) es z = _
    rw [cost_add, ih, local_energy Q (f a) comm (touch a) (off a)]
    rfl

end Locality
