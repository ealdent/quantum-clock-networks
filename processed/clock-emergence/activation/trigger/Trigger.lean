import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Algebraic parts of the three-level dial results.
All amplitudes can belong to one stationary vector.
The operator-to-energy reductions are in the accompanying note.
-/

namespace PairTrigger

/-- The two residuals fix both other amplitudes without a temporal rule.
    a is the observer eigenvalue and p the relevant carrier projection. -/
theorem constraints {R : Type} [CommRing R] (a p t x y z : R) (ht : IsUnit t) :
    (z = t*a*x ∧ t*y = t*(1-p)*x+p*z) ↔
    (z = t*a*x ∧ y = (1-p+p*a)*x) := by
  constructor
  · rintro ⟨hz,hy⟩
    refine ⟨hz, ht.mul_right_inj.mp ?_⟩
    rw [hy,hz]
    ring
  · rintro ⟨hz,hy⟩
    rw [hz,hy]
    exact ⟨rfl, by ring⟩

/-- Real phases ±1 have the same reading law with the comparison reversed. -/
theorem reverse {R : Type} [CommRing R] (a p : R) (ha : a*a=1) (hp : p*p=p) :
    (1-p+p*a)*(1-p+p*a)=1 := by
  calc
    _ = 1 + p*p*(a*a-1) + 2*(p*p-p)*(1-a) := by ring
    _ = _ := by rw [hp, ha]; ring

/-- Expectations of a sum of two single-site terms satisfy the corner law. -/
theorem corner (a b c d : ℝ) :
    (a+c)+(b+d) = (a+d)+(b+c) := by ring

/-- Works even with an arbitrary hidden sector.
    g is the spectral gap rescaled so the energy span is one. -/
theorem general_bound (e g x y z u : ℝ)
    (law : x + u = y + z) (idle : g*e ≤ x) (left : y ≤ e)
    (right : z ≤ e) (live : g ≤ u) :
    (1+e)*g ≤ 2*e := by linarith

/-- The same estimate covers leakage of the nominal code vectors.
    d bounds additive error of each compressed energy inequality. -/
theorem robust_bound (e g x y z u d : ℝ)
    (law : x + u = y + z) (idle : g*e-d ≤ x) (left : y ≤ e+d)
    (right : z ≤ e+d) (live : g-d ≤ u) :
    (1+e)*g ≤ 2*e + 4*d := by linarith

/-- A binary dial has no remaining weight. -/
theorem no_binary (g x y z u : ℝ) (law : x + u = y + z) (idle : 0 ≤ x)
    (left : y ≤ 0) (right : z ≤ 0) (live : g ≤ u) :
    g ≤ 0 := by linarith

/-- A positive energy multiplier cannot hide a nontrivial phase difference
    when the two points lie on the same unit circle and common ray from 1.
    Here d and f are real points (Re z - 1, Im z), with f = r d. -/
theorem ray (x y r : ℝ) (pos : 0 < r)
    (one : (1+x)^2+y^2=1) (two : (1+r*x)^2+(r*y)^2=1) :
    r*x=x ∧ r*y=y := by
  have h : (r-1)*(x^2+y^2) = 0 := by
    apply (mul_eq_zero.mp (show r*((r-1)*(x^2+y^2))=0 by
      nlinarith only [two,congrArg (fun a => r*a) one])).resolve_left pos.ne'
  rcases mul_eq_zero.mp h with h|h
  · rw [sub_eq_zero.mp h]
    simp
  · have hx : x=0 := by nlinarith [sq_nonneg y]
    have hy : y=0 := by nlinarith [sq_nonneg x]
    simp [hx,hy]

/-- Exact energy identity for a normalized two-component null vector
    s terminal + r hidden. -/
theorem energy (s r x z y : ℝ)
    (row : s*x + r*z = 0) (col : s*z + r*y = 0) :
    s^2*x = r^2*y := by
  nlinarith only [congrArg (fun a => s*a) row, congrArg (fun a => r*a) col]

/-- Sharp bound when the hidden corner expectations are additive. -/
theorem sharp (e g x y z u a b c d : ℝ) (small : e < 1) (nonneg : 0 ≤ e)
    (law : x + u = y + z) (hidden : a + d = b + c)
    (h0 : (1-e)*x=e*a) (h1 : (1-e)*y=e*b) (h2 : (1-e)*z=e*c)
    (upper : d ≤ 1-e) (live : g ≤ u) : g ≤ e := by
  have he : 0 < 1-e := by linarith
  have h : (1-e)*u=e*d := by
    nlinarith only [h0,h1,h2,congrArg (fun t => (1-e)*t) law,
      congrArg (fun t => e*t) hidden]
  apply le_of_mul_le_mul_left _ he
  nlinarith only [h, mul_le_mul_of_nonneg_left upper nonneg,
    mul_le_mul_of_nonneg_left live he.le]

/-- The two normalized projector overlaps are ordered for t² = p ≤ 1. -/
theorem overlaps (p : ℝ) (pos : 0 ≤ p) (small : p ≤ 1) :
    p*(1+p) ≤ 2 := by nlinarith

theorem attained (p : ℝ) :
    (1+p-1)*(2+p) = p*(1+p+1) := by ring

/-- Adding the two dark-vector equations cancels every edge term not
    probing the logical labels. These real numbers are real parts. -/
theorem record_cancel (s a b common x y : ℝ)
    (h₁ : s*a + common + x = 0) (h₂ : s*b - common - y = 0) :
    s*(a+b) = y-x := by linarith

/-- With r² the mass of the other labels, this is the scalar step
    in the memory-overlap bound. -/
theorem record_gap (s r a b x y g overlap : ℝ)
    (ns : 0 ≤ s) (nr : 0 < r)
    (low₁ : r^2*g ≤ a) (low₂ : r^2*g ≤ b)
    (cancel : s*(a+b)=y-x) (bound : y-x ≤ r*overlap) :
    2*s*r*g ≤ overlap := by
  apply le_of_mul_le_mul_left _ nr
  nlinarith only [cancel,bound,mul_le_mul_of_nonneg_left low₁ ns,
    mul_le_mul_of_nonneg_left low₂ ns]

/-- Approximation by pair terms. The two real off-diagonal elements differ
    by at most two times the norm error plus the memory-overlap allowance. -/
theorem record_distance (s r a b x y k l g d overlap : ℝ)
    (ns : 0 ≤ s) (nr : 0 < r)
    (low₁ : r^2*g ≤ a) (low₂ : r^2*g ≤ b)
    (cancel : s*(a+b)=y-x)
    (err₁ : k-x ≤ r*d) (err₂ : y-l ≤ r*d) (bound : l-k ≤ r*overlap) :
    2*s*r*g ≤ 2*d+overlap := by
  apply record_gap s r a b x y g _ ns nr low₁ low₂ cancel
  nlinarith only [err₁,err₂,bound]

/-- The omitted symmetric coupling in the construction has norm |sr|. -/
theorem saturation (s r x y : ℝ) :
    (s*r*y)^2 + (s*r*x)^2 = (s*r)^2*(x^2+y^2) := by ring

/-- A term needing the dial, a logical subsystem and all memory sites
    has support size at least the number of memory sites plus two. -/
theorem many_sites {I : Type} [DecidableEq I] (dial logical : I)
    (memories support : Finset I) (distinct : dial ≠ logical)
    (fresh : dial ∉ memories) (fresh' : logical ∉ memories)
    (hd : dial ∈ support) (hl : logical ∈ support) (hm : memories ⊆ support) :
    memories.card + 2 ≤ support.card := by
  have h : insert dial (insert logical memories) ⊆ support :=
    Finset.insert_subset hd (Finset.insert_subset hl hm)
  have bound := Finset.card_le_card h
  rw [Finset.card_insert_of_notMem (by simp [distinct,fresh]),
      Finset.card_insert_of_notMem fresh'] at bound
  exact bound

/-- Conditional product overlaps decay with the number of untouched sites. -/
theorem many_overlap {I : Type} (missed : Finset I) (f : I → ℝ)
    (m k : ℕ) (count : m+2-k ≤ missed.card) (δ : ℝ)
    (lo : 0 ≤ δ) (hi : δ ≤ 1)
    (nn : ∀ i ∈ missed, 0 ≤ f i) (ub : ∀ i ∈ missed, f i ≤ δ) :
    (∏ i ∈ missed, f i) ≤ δ^(m+2-k) := by
  calc
    _ ≤ ∏ _i ∈ missed, δ := Finset.prod_le_prod nn ub
    _ = δ^missed.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_of_le_one lo hi count

#print axioms constraints
#print axioms reverse
#print axioms corner
#print axioms general_bound
#print axioms robust_bound
#print axioms no_binary
#print axioms ray
#print axioms energy
#print axioms sharp
#print axioms overlaps
#print axioms attained
#print axioms record_cancel
#print axioms record_gap
#print axioms record_distance
#print axioms saturation
#print axioms many_sites
#print axioms many_overlap

end PairTrigger
