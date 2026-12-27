import Init

/- Amplitude-level witnesses. The first theorem works over any commutative
ring with a unit i squaring to -1. Interpret `half` as 1/2. Some
lemmas use phase and conjugate coordinates to track the Born weights.
The reconstruction proof concerns coefficient functions. Its premises
record the Hilbert-space identification of compressed ready pins. -/
namespace Coherence
open Lean.Grind

structure Pair (C : Type) where
  a : C
  b : C
  deriving DecidableEq

variable {C : Type} [CommRing C]

/-- In the plus/minus basis introduce a phase on the second vector,
then embed the two coordinates as the 00 and 11 amplitudes. -/
def twist (h p : C) (v : Pair C) : Pair C :=
  ⟨h * (v.a + v.b + p * (v.a - v.b)), h * (v.a + v.b - p * (v.a - v.b))⟩

theorem same_input (h p z : C) (half : h + h = 1) :
    twist h p ⟨z,z⟩ = ⟨z,z⟩ := by
  simp only [twist, Pair.mk.injEq]; grind

theorem untwisted (h : C) (half : h + h = 1) (v : Pair C) :
    twist h 1 v = v := by
  cases v
  simp only [twist, Pair.mk.injEq]; grind

theorem unit_phase (h p q : C) (half : h + h = 1) (inv : p*q=1) (v : Pair C) :
    twist h q (twist h p v) = v := by
  cases v
  simp only [twist, Pair.mk.injEq]; grind

def record (h p q : C) (v : Pair C) : C :=
  (twist h p v).b * (twist h q v).b

theorem same_natural_opposite_predictions (h i : C) (half : h+h=1) (hi : i*i = -1) :
    (∀ z, twist h 1 ⟨z,z⟩ = twist h i ⟨z,z⟩) ∧
    record h 1 1 ⟨0,1⟩ - record h 1 1 ⟨1,0⟩ = 1 ∧
    record h i (-i) ⟨0,1⟩ = h ∧ record h i (-i) ⟨1,0⟩ = h := by
  refine ⟨fun z => (same_input h 1 z half).trans (same_input h i z half).symm, ?_⟩
  simp only [record,twist]; grind

/-- Coordinate change in an assignment of local labels. -/
def put {I X : Type} [DecidableEq I] (x : I → X) (i : I) (b : X) : I → X :=
  fun j => if i=j then b else x j

variable {I X : Type} [DecidableEq I]

/-- A common zero of all compressed rank-one pins satisfies `aligned`.
b is a configuration on which all requested amplitudes are nonzero. -/
def aligned (a : I → X → C) (b : I → X) (c : (I → X) → C) : Prop :=
  ∀ x i, a i (b i) * c x = a i (x i) * c (put x i (b i))

def reduceAt (b x : I → X) : List I → (I → X)
  | [] => x
  | i :: is => reduceAt b (put x i (b i)) is

theorem covers (b x : I → X) (is : List I) (j : I) (h : j ∈ is ∨ x j = b j) :
    reduceAt b x is j = b j := by
  induction is generalizing x with
  | nil => simpa [reduceAt] using h
  | cons i is ih =>
    rw [reduceAt]
    apply ih
    simp only [List.mem_cons] at h
    unfold put
    split <;> grind

def fac (a : I → X → C) (x : I → X) : List I → C
  | [] => 1
  | i :: is => a i (x i) * fac a x is

omit [DecidableEq I] in
theorem fac_eq (a : I → X → C) (x y : I → X) (is : List I)
    (h : ∀ j ∈ is, x j = y j) : fac a x is = fac a y is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [fac, fac, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem reconstruct (a : I → X → C) (b : I → X) (c : (I → X) → C)
    (h : aligned a b c) (is : List I) (nd : is.Nodup) (x : I → X) :
    fac a b is * c x = fac a x is * c (reduceAt b x is) := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp nd
    have e := ih hn (put x i (b i))
    have hs : fac a (put x i (b i)) is = fac a x is := by
      apply fac_eq
      intro j hj
      have hij : i ≠ j := by intro eq; exact hne (eq.symm ▸ hj)
      simp [put,hij]
    rw [hs] at e
    have ht := h x i
    rw [fac, fac, reduceAt]
    grind

/-- Includes target vectors with some zero coordinates. A nonzero
reference product makes the solution ray unique over a field. -/
theorem rigid (a : I → X → C) (b : I → X) (c : (I → X) → C)
    (h : aligned a b c) (is : List I) (nd : is.Nodup) (all : ∀ i, i ∈ is)
    (x : I → X) : fac a b is * c x = fac a x is * c b := by
  have e : reduceAt b x is = b := funext fun j => covers b x is j (Or.inl (all j))
  rw [reconstruct a b c h is nd x,e]

end Coherence
