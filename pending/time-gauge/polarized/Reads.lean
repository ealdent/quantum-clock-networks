import Interact

/- **Time read off from numbers.** One wave of the first polarization is a clock. The overlap of the wave with itself at two instants is one number. This number gives the time between the instants, with its sign, in Planck times. -/
namespace Reads
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Interact
open scoped ComplexConjugate InnerProductSpace

/-- One wave of the first polarization. -/
noncomputable def straight (z : Right) : Waves := create false false z empty

theorem straight_inner (y z : Right) : ⟪straight y, straight z⟫_ℂ = 1 + (conj y.1 + z.1 - 1)⁻¹ := by
  have h : product (back (entry false false y vac)) (entry false false z vac) = product vac (lower false false y.bar (entry false false z vac)) := by rw [back_entry, back_vac, product_entry]
  refine h.trans ?_
  have n1 : conj y.1 + z.1 - 1 ≠ 0 := sum_ne' y.bar z
  have n2 : (conj y.1 + z.1) ^ 2 - 1 ≠ 0 := square_ne y.bar z
  rw [exchange, show y.bar.1 = conj y.1 from rfl]
  simp only [lower_vac, Fintype.sum_bool, if_true, reduceCtorEq, if_false, map_zero, smul_zero, zero_add, map_add, map_smul, smul_eq_mul, empty_entry, empty_one]
  field_simp
  ring

/-- **The time between two instants is the imaginary part of one number.** -/
theorem reads (z : Right) (s t : ℝ) : t - s = ((⟪pass s (straight z), pass t (straight z)⟫_ℂ - 1)⁻¹).im := by
  have e : ∀ t, pass t (straight z) = straight (shifted (later t) z) := fun t => (pass_create t _ _ z empty).trans (by rw [pass_empty]; rfl)
  rw [e, e, straight_inner, add_sub_cancel_left, inv_inv]
  simp [shifted, later]
  ring

#print axioms straight_inner
#print axioms reads
end Reads
