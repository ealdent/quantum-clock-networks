import Std
/-! Finite checks of the undirected pair construction. The lists below
store the exact allowed pairs on successive legs and their allowed third
symbols. The Lean kernel reduces all finite propositions directly. -/
open Lean.Grind Std
namespace Triangle
abbrev S := Fin 4
def allowed (a b : S) : Bool :=
  ((a==0) && (b==0 || b==1)) || ((a==1) && (b != 0)) || ((2≤a) && (b==0))
def word (a b c : S) : Bool := allowed a b && allowed b c && allowed c a
def flip (a : S) : S := ⟨a.val ^^^ 1, by revert a; decide +kernel⟩
def first (a b : S) := (a==0 && b==0) || (a==1 && 2≤b)
def second (a b : S) := (a==1 && b==1) || (2≤a && b==0)
theorem reflection : ∀ a b, allowed a b = allowed (flip b) (flip a) := by decide +kernel
theorem cyclic : ∀ a b c, word a b c = word b c a := by decide +kernel
theorem exterior_zero : ∀ a b c, first a b → (word a b c ↔ c=0) := by decide +kernel
theorem exterior_one : ∀ a b c, second a b → (word a b c ↔ c=1) := by decide +kernel
theorem all_words : ∀ a b c, word a b c ↔
    (a=0 ∧ b=0 ∧ c=0) ∨ (a=1 ∧ b=1 ∧ c=1) ∨
    (2≤a ∧ b=0 ∧ c=1) ∨ (2≤b ∧ c=0 ∧ a=1) ∨ (2≤c ∧ a=0 ∧ b=1) := by decide +kernel
theorem memory_formula : ∀ a b c, word a b c →
    a.val/2 = (1-b.val%2)*(c.val%2) := by decide +kernel
theorem boundary : ∀ a b c, word a b c → (a=2 ∨ a=0) → (b=0 ∨ b=1) → (c=2 ∨ c=1) →
    (a=2 ∧ b=0 ∧ c=1) ∨ (a=0 ∧ b=1 ∧ c=2) := by decide +kernel
theorem herald : ∀ a b, word a b 0 ↔ (a=0 ∧ b=0) ∨ (a=1 ∧ (b=2 ∨ b=3)) := by decide +kernel

variable {F : Type} [Field F]
/-- Complex ratios may be compared without taking phases or square roots. -/
theorem link (a b x y d : F) (na : a ≠ 0) (nb : b ≠ 0) (nd : d ≠ 0)
    (eq : x*b=y*a) : x/(a*d)=y/(b*d) := by grind

theorem single_ray (p q : S → F) (a : S) (ha : p a ≠ 0)
    (eq : ∀ i j, q i * p j = q j * p i) :
    ∃ z, ∀ i, q i = z * p i := by
  refine ⟨q a / p a,?_⟩
  intro i
  have e := eq i a
  grind

/-- The two stars on the admissible triangle determine one global ratio. -/
theorem connected {Y : Type} (f : S → S → S → Y)
    (left : ∀ a b c, word a b c → (a=0 ∨ b=0 ∨ c=0) → f a b c = f 0 0 0)
    (right : ∀ a b c, word a b c → (a=1 ∨ b=1 ∨ c=1) → f a b c = f 1 1 1)
    (a b c : S) (w : word a b c) : f a b c = f 0 0 0 := by
  have middle : word 2 0 1 := by decide
  have same := (right 2 0 1 middle (by simp)).symm.trans (left 2 0 1 middle (by simp))
  have h := (all_words a b c).mp w
  by_cases l : a=0 ∨ b=0 ∨ c=0
  · exact left a b c w l
  · exact (right a b c w (by grind)).trans same

#print axioms reflection
#print axioms cyclic
#print axioms exterior_zero
#print axioms exterior_one
#print axioms all_words
#print axioms memory_formula
#print axioms boundary
#print axioms herald
#print axioms link
#print axioms single_ray
#print axioms connected
end Triangle
