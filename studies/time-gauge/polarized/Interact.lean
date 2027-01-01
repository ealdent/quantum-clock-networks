import Emergent

/- **The two polarizations act on each other.** Two waves of one kind can be made in either order. A wave of the first and a wave of the second polarization cannot. -/
namespace Interact
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Emergent
open scoped ComplexConjugate InnerProductSpace

/-- **Two waves of one kind do not notice in which order they were made.** -/
theorem alike (a b : Bool) (z x : Right) (q : State) : entry a b z (entry a b x q) = entry a b x (entry a b z q) := by
  have h : ∀ z x : Right, (z.1 - x.1 + 1) • (entry a b z (entry a b x q) - entry a b x (entry a b z q)) = 0 := fun z x => by
    have := order z x a b a b q
    rw [smul_sub, add_smul, add_smul, one_smul, one_smul, this, sub_self]
  by_cases e : z.1 - x.1 + 1 = 0
  · have n : x.1 - z.1 + 1 ≠ 0 := fun e' => by
      have : (2 : ℂ) = 0 := by linear_combination e + e'
      exact two_ne_zero this
    exact (sub_eq_zero.mp ((smul_eq_zero.mp (h x z)).resolve_left n)).symm
  · exact sub_eq_zero.mp ((smul_eq_zero.mp (h z x)).resolve_left e)

theorem empty_one : product vac vac = 1 := by rw [vac, product_state, meet_bare, close_bare]

theorem empty_entry (c d : Bool) (z : Right) (q : State) : product vac (entry c d z q) = if c = d then product vac q else 0 := by
  rw [product_comm, product_entry, lower_vac]
  split_ifs
  · exact product_comm _ _
  · exact map_zero _

/-- First the wave of the second polarization is made, then the one of the first. -/
theorem straight_after (y z x : Right) : ⟪crossed y, create false false z (create false true x empty)⟫_ℂ = (conj y.1 + z.1) ^ 2 * (conj y.1 + x.1) / (((conj y.1 + z.1) ^ 2 - 1) * ((conj y.1 + x.1) ^ 2 - 1)) := by
  have h : product (back (entry false true y vac)) (entry false false z (entry false true x vac)) = product vac (lower false true y.bar (entry false false z (entry false true x vac))) := by rw [back_entry, back_vac, product_entry]
  refine h.trans ?_
  rw [exchange, exchange, show y.bar.1 = conj y.1 from rfl]
  simp only [lower_vac, Fintype.sum_bool, if_true, reduceCtorEq, if_false, map_zero, smul_zero, add_zero, zero_add, map_add, map_smul, smul_eq_mul, empty_entry, empty_one]
  generalize conj y.1 + z.1 = s
  generalize conj y.1 + x.1 = t
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- First the wave of the first polarization is made, then the one of the second. -/
theorem crossed_after (y z x : Right) : ⟪crossed y, create false true x (create false false z empty)⟫_ℂ = (conj y.1 + z.1) * (conj y.1 + z.1 + 1) * (conj y.1 + x.1) / (((conj y.1 + z.1) ^ 2 - 1) * ((conj y.1 + x.1) ^ 2 - 1)) := by
  have h : product (back (entry false true y vac)) (entry false true x (entry false false z vac)) = product vac (lower false true y.bar (entry false true x (entry false false z vac))) := by rw [back_entry, back_vac, product_entry]
  refine h.trans ?_
  have s1 : lower false true y.bar (entry false false z vac) = 0 := by
    rw [exchange]
    simp [lower_vac]
  have s2 : product vac (lower false false y.bar (entry false false z vac)) = ((conj y.1 + z.1) ^ 2 - 1)⁻¹ * ((conj y.1 + z.1) * (conj y.1 + z.1 + 1)) := by
    rw [exchange, show y.bar.1 = conj y.1 from rfl]
    simp only [lower_vac, Fintype.sum_bool, if_true, reduceCtorEq, if_false, map_zero, smul_zero, zero_add, map_add, map_smul, smul_eq_mul, empty_entry, empty_one]
    ring
  rw [exchange, show y.bar.1 = conj y.1 from rfl, s1]
  simp only [Fintype.sum_bool, if_true, reduceCtorEq, if_false, map_zero, smul_zero, zero_add, map_add, map_smul, smul_eq_mul, empty_entry, s2, mul_zero]
  generalize conj y.1 + z.1 = s
  generalize conj y.1 + x.1 = t
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- **The price of the other order**, seen by a single wave of the second polarization. -/
theorem price (y z x : Right) : ⟪crossed y, create false false z (create false true x empty) - create false true x (create false false z empty)⟫_ℂ = -((conj y.1 + z.1) * (conj y.1 + x.1) / (((conj y.1 + z.1) ^ 2 - 1) * ((conj y.1 + x.1) ^ 2 - 1))) := by
  rw [inner_sub_right, straight_after, crossed_after]
  ring

/-- **Waves of different polarization act on each other**: at no two points can they be made in either order. In a theory of free waves they could. -/
theorem act (z x : Right) : create false false z (create false true x empty) ≠ create false true x (create false false z empty) := fun e => by
  have p := price z z x
  rw [e, sub_self, inner_zero_right, zero_eq_neg] at p
  exact div_ne_zero (mul_ne_zero (sum_ne z.bar z) (sum_ne z.bar x)) (mul_ne_zero (square_ne z.bar z) (square_ne z.bar x)) p

#print axioms alike
#print axioms empty_one
#print axioms empty_entry
#print axioms straight_after
#print axioms crossed_after
#print axioms price
#print axioms act
end Interact
