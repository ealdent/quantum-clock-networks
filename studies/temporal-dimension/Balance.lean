import Std

/-!
Directional information in a channel's normalized Choi state.
A and B are input references, C and D outputs. Lowercase a,b,c,d
are log dimensions. Write bd, ac, abd, abc, h for entropies of the
corresponding registers and the entire state. Substitute S(A) = a,
S(B) = b and S(AB) = a+b throughout. This file proves the algebraic
implications of entropy bounds taken as hypotheses. It does not derive
those inequalities from density matrices or construct a channel.
-/

open Lean.Grind Std
namespace ChoiBalance
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

structure Bounds (a b c d bd ac abd abc h : R) : Prop where
  size : a + b = c + d
  nonneg : 0 ≤ h
  pairLo : -h ≤ bd - ac
  pairHi : bd - ac ≤ h
  abdLo : a + b - d ≤ abd
  abdHi : abd ≤ c + h
  abcLo : a + b - c ≤ abc
  abcHi : abc ≤ d + h

/-- I(A : BD) = I(A : D | B) for product input references. -/
def Jf (a bd abd : R) := a + bd - abd

/-- I(B : AC) = I(B : C | A) for product input references. -/
def Jr (b ac abc : R) := b + ac - abc

variable {a b c d bd ac abd abc h : R}

/-- Two-sided deviation from the dimension imbalance. -/
theorem signed_balance (e : Bounds a b c d bd ac abd abc h) :
    -(2*h) ≤ Jf a bd abd - Jr b ac abc - 2*(a-c) ∧
    Jf a bd abd - Jr b ac abc - 2*(a-c) ≤ 2*h := by
  cases e
  unfold Jf Jr
  grind

/-- No entropy leakage gives the exact signed law. -/
theorem pure_balance (e : Bounds a b c d bd ac abd abc h) (hz : h = 0) :
    Jf a bd abd - Jr b ac abc = 2*(a-c) := by
  have bound := signed_balance e
  grind

/-- Matching the local input and output dimensions removes the offset. -/
theorem balanced_cost (e : Bounds a b c d bd ac abd abc h) (matchA : a = c) :
    (Jf a bd abd - Jr b ac abc) / 2 ≤ h ∧
    (Jr b ac abc - Jf a bd abd) / 2 ≤ h := by
  have bound := signed_balance e
  have h2 : (2 : R) ≠ 0 := by grind
  have half := Field.mul_inv_cancel h2
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  have twice (x : R) : 2*(x*2⁻¹) = x := by grind
  have t1 := twice (Jf a bd abd - Jr b ac abc)
  have t2 := twice (Jr b ac abc - Jf a bd abd)
  grind

/-- Upper equality requires simultaneous saturation of all three relevant bounds. -/
theorem upper_iff (e : Bounds a b c d bd ac abd abc h) :
    Jf a bd abd - Jr b ac abc - 2*(a-c) = 2*h ↔
    bd - ac = h ∧ abd = c ∧ abc = d + h := by
  cases e
  unfold Jf Jr
  grind

/-- Lower equality exchanges the roles of the two directions. -/
theorem lower_iff (e : Bounds a b c d bd ac abd abc h) :
    Jf a bd abd - Jr b ac abc - 2*(a-c) = -(2*h) ↔
    bd - ac = -h ∧ abd = c + h ∧ abc = d := by
  cases e
  unfold Jf Jr
  grind

/-- Entropy data for transmission A to D, discarding B's input and
resetting C to a pure state. The reverse information vanishes. -/
theorem sharp (r : R) (hr : 0 ≤ r) :
    Bounds r r r r (2*r) r r (2*r) r ∧
    Jf r (2*r) r = 2*r ∧ Jr r r (2*r) = 0 ∧
    Jf r (2*r) r - Jr r r (2*r) = 2*r := by
  unfold Jf Jr
  constructor
  · constructor <;> grind
  · grind

#print axioms signed_balance
#print axioms pure_balance
#print axioms balanced_cost
#print axioms upper_iff
#print axioms lower_iff
#print axioms sharp
end ChoiBalance
