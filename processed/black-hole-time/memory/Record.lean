import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace HoleRecord

/-- On a linked code, pinching the pointer loses half the mean square of
    a difference of projections. The signed score change is its first
    moment with the sign set by the tag. This is the spectral reduction. -/
theorem disturbance {I : Type} [Fintype I] (p d : I → ℝ)
    (nonneg : ∀ i, 0 ≤ p i) (unit : ∑ i, p i = 1) (gain loss : ℝ)
    (first : ∑ i, p i * d i = gain) (second : ∑ i, p i * (d i)^2 = 2*loss) :
    gain^2 ≤ 2*loss := by
  have h : 0 ≤ ∑ i, p i * (d i - gain)^2 :=
    sum_nonneg fun i _ => mul_nonneg (nonneg i) (sq_nonneg _)
  have m : (∑ i, p i * (d i - gain)^2) =
      2*loss - (2*gain)*gain + gain^2 := by
    calc
      _ = ∑ i, (p i * (d i)^2 - (2*gain)*(p i*d i) + gain^2 * p i) :=
          sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
                       second, first, unit, mul_one]
  linarith

/-- A pre-existing classical pointer in either contact sector yields
    the stronger linear bound, by the two possible directions of mismatch. -/
theorem classical_record (a b gain loss : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hgain : gain = a-b) (hloss : 2*loss = a+b) :
    |gain| ≤ 2*loss := by
  rw [abs_le]
  constructor <;> linarith

/-- Two blocks of a unitary mix low detector states with high ones.
    Summing their row and column masses gives reciprocity. -/
theorem exchange (same absorbed emitted dimension : ℝ)
    (row : same+emitted=dimension) (col : same+absorbed=dimension) :
    absorbed = emitted := by linarith

variable {E : Type} [Fintype E]

/-- Sum the exchange identity with the thermal weights. -/
theorem reciprocity (w t : E → ℝ) (r : ℝ) :
    (∑ e, (r*w e)*t e) = r * ∑ e, w e*t e := by
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by ring

/-- One projector defines a local integer matching capacity.
    x,y are the weights of the emitted/absorbed blocks at the 'guess zero'
    rows, l is the lower 'guess zero' rank, h the upper 'guess one' rank. -/
theorem block (x y t : ℝ) (l h : ℕ)
    (A : x ≤ t) (B : 0 ≤ y) (C : x ≤ l) (D : t-y ≤ h) :
    x-y ≤ min t (↑(min l h) : ℝ) := by
  rw [Nat.cast_min]
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

/-- The budget and matching bounds hold simultaneously. -/
theorem upper (w t d : E → ℝ) (k : E → ℕ) (nn : ∀ i, 0 ≤ w i)
    (one : ∀ i, d i ≤ min (t i) (↑(k i) : ℝ))
    (F : ℝ) (budget : ∑ i, w i*t i ≤ F) :
    ∑ i, w i*d i ≤ min F (∑ i, w i*(k i : ℝ)) := by
  apply le_min
  · exact le_trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((one i).trans (min_le_left _ _)) (nn i)) budget
  · exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((one i).trans (min_le_right _ _)) (nn i)

/-- At a shared level the paired slots from neighboring gaps cannot overlap. -/
theorem disjoint (incoming outgoing chosen g : ℕ)
    (p : outgoing ≤ chosen) (q : incoming ≤ g-chosen) (r : chosen ≤ g) :
    incoming+outgoing ≤ g := by omega

/-- Uniform partial rotations on all the selected pairs achieve every
    budget between zero and their full weight. -/
theorem attain (w : E → ℝ) (k : E → ℕ) (F : ℝ) (f : 0 ≤ F) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
       ∑ i, w i*(s*(k i : ℝ)) = min F (∑ i, w i*(k i : ℝ)) := by
  let K := ∑ i, w i*(k i : ℝ)
  have eq (s : ℝ) : (∑ i, w i*(s*(k i : ℝ))) = s*K := by
    unfold K
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  by_cases h : F < K
  · have hp : 0 < K := lt_of_le_of_lt f h
    refine ⟨F/K,div_nonneg f hp.le,(div_le_one hp).mpr h.le,?_⟩
    rw [eq, div_mul_cancel₀ _ hp.ne', min_eq_left h.le]
  · refine ⟨1, zero_le_one, le_rfl, ?_⟩
    rw [eq, one_mul, min_eq_right (le_of_not_gt h)]

/-- A full matching has unit weight only if every detector level is covered. -/
theorem full (w : E → ℝ) (k g : E → ℕ) (pos : ∀ i, 0 < w i)
    (cap : ∀ i, k i ≤ g i) (norm : ∑ i, w i*(g i : ℝ) = 1) :
    (∑ i, w i*(k i : ℝ)) = 1 ↔ ∀ i, k i = g i := by
  rw [← norm, ← sub_eq_zero, ← sum_sub_distrib]
  constructor
  · intro h
    by_contra u
    push_neg at u
    obtain ⟨i,hi⟩ := u
    have lt : (∑ j, (w j*(k j : ℝ) - w j*(g j : ℝ))) < 0 := by
      apply sum_neg'
      · intro j _
        exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cap j)) (pos j).le)
      · exact ⟨i,mem_univ i,sub_neg.mpr (mul_lt_mul_of_pos_left
          (Nat.cast_lt.mpr (lt_of_le_of_ne (cap i) hi)) (pos i))⟩
    exact lt.ne h
  · intro h
    exact sum_eq_zero (fun i _ => by rw [h i,sub_self])

theorem silent (a f r V : ℝ) (p : 0 < r) (resp : 0 ≤ V)
    (balance : f = r*a) (none : f = 0) (bound : V ≤ (1+r)*a) :
    a = 0 ∧ V = 0 := by
  have x := (mul_eq_zero.mp (balance.symm.trans none)).resolve_left p.ne'
  rw [x, mul_zero] at bound
  exact ⟨x,le_antisymm bound resp⟩

/-- At the matching thermal prior the average energy shift vanishes for
    any coupling. This is different from strict silence. -/
theorem neutral (a f r p : ℝ) (balance : f = r*a) (thermal : p = r*(1-p)) :
    p*a-(1-p)*f = 0 := by
  rw [balance]
  linarith only [congrArg (fun x : ℝ => x*a) thermal]

#print axioms disturbance
#print axioms classical_record
#print axioms exchange
#print axioms reciprocity
#print axioms block
#print axioms upper
#print axioms disjoint
#print axioms attain
#print axioms full
#print axioms silent
#print axioms neutral
end HoleRecord
