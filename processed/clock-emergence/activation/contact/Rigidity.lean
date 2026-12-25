import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open Finset
namespace RootBlind

/-- The mixed-difference test removes dependence on the next bit
    from a difference transported across a link. -/
theorem peel {D : Type} [AddCommGroup D] (U : D →+ D)
    (moves : ∀ x, U x = x → x = 0) (p q : D)
    (h : U p - U q - (p - q) = 0) : p = q := by
  apply sub_eq_zero.mp
  apply moves
  rw [map_sub]
  exact sub_eq_zero.mp h

/-- A cycle with at most one viable corner cannot satisfy the pair condition
    except by setting all four entries to zero. -/
theorem cycle {D : Type} [AddCommGroup D] (a b c d : D)
    (mixed : a + d = b + c)
    (ab : a = 0 ∨ b = 0) (ac : a = 0 ∨ c = 0) (ad : a = 0 ∨ d = 0)
    (bc : b = 0 ∨ c = 0) (bd : b = 0 ∨ d = 0) (cd : c = 0 ∨ d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha : a = 0 := by
    by_contra h
    simp [ab.resolve_left h, ac.resolve_left h, ad.resolve_left h, h] at mixed
  have hb : b = 0 := by
    by_contra h
    simp [ha, bc.resolve_left h, bd.resolve_left h] at mixed
    exact h mixed.symm
  simp [ha, hb] at mixed
  simp [ha, hb, mixed] at cd ⊢
  exact cd

variable {V E M : Type} [DecidableEq E] [Fintype E]
/-- Vectors in the common tag space, represented by their squared lengths,
    real inner products and squared distances. -/
structure MetricData (len : M → ℝ) (dot dist : M → M → ℝ) : Prop where
  expand : ∀ u v, dist u v = len u + len v - 2 * dot u v
  nn : ∀ u v, 0 ≤ dist u v
  eq : ∀ u v, dist u v = 0 → u = v

theorem overlap {I : Type} [Fintype I] {len : M → ℝ} {dot dist : M → M → ℝ}
    (met : MetricData len dot dist) (u v : I → M)
    (hu : ∑ i, len (u i) = 1) (hv : ∑ i, len (v i) = 1)
    (hd : ∑ i, dot (u i) (v i) = 1) (i : I) : u i = v i := by
  have h : ∑ j, dist (u j) (v j) = 0 := by
    simp_rw [met.expand]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hu, hv, hd]
    norm_num
  exact met.eq _ _ ((sum_eq_zero_iff_of_nonneg (fun j _ => met.nn (u j) (v j))).mp h i
    (mem_univ i))

/-- The reduced local equation at the meeting of two links splits into
    two equalities by independence of identity and the link matrix.
    It is required with the chosen edge f in the second position. -/
def Split (m : V → Finset E → M) (r : V) (e f : E) : Prop :=
  ∀ x : Finset E, e ∉ x → f ∉ x →
    m r (insert f x) = m r x ∧
    m r (insert f (insert e x)) = m r (insert e x)

/-- If each switch has a neighbor, the root-independent operation
    returns the entire setting wave with one fixed environment tag. -/
theorem rigid {len : M → ℝ} {dot dist : M → M → ℝ}
    (met : MetricData len dot dist) (m : V → Finset E → M) (adj : V → V → Prop)
    (conn : ∀ p : V → Prop, (∀ v w, adj v w → (p v ↔ p w)) → ∀ r s, p r → p s)
    (unit : ∀ r, ∑ x, len (m r x) = 1)
    (keep : ∀ r s, adj r s → ∑ x, dot (m r x) (m s x) = 1)
    (locality : ∀ f, ∃ r e, e ≠ f ∧ Split m r e f)
    (r s : V) (x : Finset E) : m r x = m s ∅ := by
  have same (u v : V) (y : Finset E) : m u y = m v y := by
    apply conn (fun w => m u y = m w y) _ u v rfl
    intro i j hi
    have g := overlap met (m i) (m j) (unit i) (unit j) (keep i j hi) y
    simp only [g]
  induction x using Finset.induction_on with
  | empty => exact same r s _
  | @insert f y hf ih =>
    obtain ⟨w,e,different,h⟩ := locality f
    rw [same r w, ← ih, same r w y]
    by_cases k : e ∈ y
    · have q := (h (y.erase e) (notMem_erase _ _) (fun t => hf (mem_of_mem_erase t))).2
      rw [insert_erase k] at q
      exact q
    · exact (h y k hf).1

/-- Equality case for a sum of adjacent-root inner products.
    The two group sums are fixed by comparing the I and U coefficients. -/
theorem groupSums {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p]
    (d : I → ℝ) (a b : ℝ)
    (x : ∑ i, (if p i then d i else 0) = a)
    (y : ∑ i, (if p i then 0 else d i) = b)
    (h : a + b = 1) : ∑ i, d i = 1 := by
  rw [← h, ← x, ← y, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

/-- Loss of the distinct endpoint condition permits exact concentration on
    equal settings even though each individual setting is fair. -/
theorem paired (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1) :
    (s+t)^2/2 = 1+s*t ∧ (s+t)^2/2+(s-t)^2/2 = 2 := by
  constructor <;> nlinarith

/-- Uniform unambiguous readout and steering bounds on three vertices.
    The two dual matrices have the same extreme eigenvector up to signs. -/
theorem pathBound (s p : ℝ) (hs : s*s = 17) (pos : 0 < s)
    (test : (5+s)*p ≤ 2) : p ≤ (5-s)/4 := by
  apply le_of_mul_le_mul_left _ (show 0 < 5+s by linarith)
  nlinarith

theorem steering (s p : ℝ) (hs : s*s = 17) (pos : 0 < s)
    (test : (5+s)*p ≤ 4) : p ≤ (5-s)/2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 5+s by linarith)
  nlinarith

/-- Weighted Laplacian certificate for a diagonal packing on a tree. -/
theorem packingEdge (a b z w k : ℝ) (hz : z ≠ 0) (hw : w ≠ 0) :
    k*(w/z*a^2 + z/w*b^2 - 2*a*b) = k/(z*w)*(w*a-z*b)^2 := by
  field_simp
  ring

#print axioms peel
#print axioms cycle
#print axioms overlap
#print axioms rigid
#print axioms groupSums
#print axioms paired
#print axioms pathBound
#print axioms steering
#print axioms packingEdge
end RootBlind
