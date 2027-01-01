import LocalGenerators

/-! # The contact Hessian vanishes on separated variations

A direction v and a test w are separated if no component of v is
nonzero where any component of w is nonzero. Closed supports may touch.
The argument uses finite commutator order for every smooth multiplier.
No Schwartz kernel theorem is needed.
-/
noncomputable section
namespace Wheeler
open TorusSpace

variable {J : Type}

def Separated (v w : Fields J) : Prop := ∀ i j, v i * w j = 0

theorem separated_iff (v w : Fields J) :
    Separated v w ↔ ∀ x : Point, ∀ i j, eval x (v i) = 0 ∨ eval x (w j) = 0 := by
  constructor
  · intro h x i j
    apply mul_eq_zero.mp
    rw [← map_mul, h i j, map_zero]
  · intro h i j
    apply eval_ext
    intro x
    rw [map_mul, map_zero]
    exact mul_eq_zero.mpr (h x i j)

theorem separated_support (v w : Fields J) :
    Separated v w ↔ ∀ i j, Disjoint (Function.support fun x => eval x (v i))
      (Function.support fun x => eval x (w j)) := by
  rw [separated_iff]
  constructor
  · intro h i j
    exact Set.disjoint_left.mpr (fun {x} a b => (h x i j).elim a b)
  · intro h x i j
    by_cases hv : eval x (v i) = 0
    · exact .inl hv
    · exact .inr (by by_contra hw; exact Set.disjoint_left.mp (h i j) hv hw)

open Contact in
private theorem local_zero (T : Module.End ℝ (Fields J)) (v : Fields J) (s : R)
    (hl : Local (fieldMult J s) (fieldMult J s) T) (hv : fieldMult J s v = 0)
    (x : Point) (hx : eval x s ≠ 0) (j : J) : eval x (T v j) = 0 := by
  obtain ⟨n,hn⟩ := hl
  induction n generalizing T with
  | zero =>
    change T = 0 at hn
    rw [hn, LinearMap.zero_apply, Pi.zero_apply, map_zero]
  | succ n ih =>
    have e := ih (delta (fieldMult J s) (fieldMult J s) T) hn
    simp only [delta_apply, LinearMap.sub_apply, LinearMap.comp_apply, hv, map_zero,
      zero_sub, Pi.neg_apply, fieldMult_apply, map_neg, map_mul, neg_eq_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hx

theorem local_separated [Fintype J] (T : Module.End ℝ (Fields J))
    (hl : ∀ s, Contact.Local (Contact.fieldMult J s) (Contact.fieldMult J s) T)
    {v w : Fields J} (h : Separated v w) : pairing (T v) w = 0 := by
  rw [pairing_def]
  apply Finset.sum_eq_zero
  intro j _
  have hw : Contact.fieldMult J (w j) v = 0 := by
    funext i
    rw [Contact.fieldMult_apply, mul_comm, h i j, Pi.zero_apply]
  have e : T v j * w j = 0 := by
    apply eval_ext
    intro x
    rw [map_mul, map_zero]
    by_cases e : eval x (w j) = 0
    · rw [e, mul_zero]
    · rw [local_zero T v (w j) (hl _) hw x e j, zero_mul]
  rw [e, map_zero]

namespace Region
variable [Fintype J] [DecidableEq J] (B : Region J) (z : B.Config)

theorem hess_separated (a : B.Form) {v w : Fields J} (h : Separated v w) :
    pairing (B.hess z a v) w = 0 :=
  local_separated _ (B.hess_local z a) h

theorem diagonal_separated (F : Poly B.Form) {v w : Fields J} (h : Separated v w) :
    pairing (B.calculus.diagonal z F v) w = 0 := by
  apply local_separated _ _ h
  intro s
  induction F with
  | lit => exact Contact.Local.zero _ _
  | atom a => exact B.hess_local z a s
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact (a.smul _).add (b.smul _)

theorem second_separated (F : Poly B.Form) {v w : Fields J} (h : Separated v w) :
    pairing (B.calculus.secondMap z F v) w = pairing (B.calculus.mixed z F v) w := by
  rw [Calculus.secondMap, LinearMap.add_apply, map_add, LinearMap.add_apply,
    B.diagonal_separated z F h, zero_add]

#print axioms separated_support
#print axioms local_separated
#print axioms hess_separated
#print axioms diagonal_separated
#print axioms second_separated
end Region
end Wheeler
