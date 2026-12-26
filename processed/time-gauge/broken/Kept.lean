import Wave

/- The symmetry can be broken without losing time. In the universe of `Wave`
   there is a state that obeys all timeless constraints. -/
namespace Kept
open Finset Matrix Table Bend Curve Model Exchange Four Timeless Sign Bundle Frame Motion Wave
open Light hiding ray

variable (α ε : ℝ)

/-- The state. The first two numbers are for the excitation in the first part,
    the other two for the excitation in the second part. -/
noncomputable def ψ : Fin 2 ⊕ Fin 2 → Fun
  | .inl 0 => num 2 * (u 1 1 * z 1)
  | .inl 1 => -(num 2 * (u 1 0 * z 1))
  | .inr b => w 1 b * z 1

theorem look_act (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (s : Fin 2 ⊕ Fin 2) (x : Place) : look x (act M ψ s) =
    M s (.inl 0) * (2 * (x.G 1 1 * x.z 1)) - M s (.inl 1) * (2 * (x.G 1 0 * x.z 1)) +
      (M s (.inr 0) * (star (x.G 1 0) * x.z 1) + M s (.inr 1) * (star (x.G 1 1) * x.z 1)) := by
  simp only [act, Fintype.sum_sum_type, Fin.sum_univ_two, map_add, map_mul, num_eq, ψ, look_num, look_u, look_w, look_z,
    map_neg]
  ring

theorem rev_pauli (v : Fin 4 → ℝ) : rev v 0 0 = pauli v 1 1 ∧ rev v 0 1 = - pauli v 0 1 ∧ rev v 1 0 = - pauli v 1 0 ∧
    rev v 1 1 = pauli v 0 0 := by
  rw [pauli_her]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp [rev, ver, her]

theorem steps (v : Fin 4 → ℝ) (s : Fin 2 ⊕ Fin 2) : P α ε v (ψ s) + act (exchange (-1) (v, 0)) ψ s = 0 := by
  obtain ⟨r0, r1, r2, r3⟩ := rev_pauli v
  have I2 := Complex.I_mul_I
  refine look_ext fun x => ?_
  have det := x.det
  have det' : star (x.G 0 0) * star (x.G 1 1) - star (x.G 0 1) * star (x.G 1 0) = 1 := by
    have := congrArg star x.det
    simpa using this
  have q : ((-1 / 4 : ℝ) : ℂ) = -1 / 4 := by push_cast; ring
  let t : ℂ := (x.G 0 0 * pauli v 0 0 * star (x.G 1 0) + x.G 0 0 * pauli v 0 1 * star (x.G 1 1) +
    x.G 0 1 * pauli v 1 0 * star (x.G 1 0) + x.G 0 1 * pauli v 1 1 * star (x.G 1 1) -
    (x.G 1 0 * pauli v 0 0 * star (x.G 0 0) + x.G 1 0 * pauli v 0 1 * star (x.G 0 1) +
      x.G 1 1 * pauli v 1 0 * star (x.G 0 0) + x.G 1 1 * pauli v 1 1 * star (x.G 0 1))) * x.z 1
  rw [map_add, look_act, map_zero, exchange_apply]
  rcases s with a | a <;> revert a <;> refine pair ?_ ?_ <;>
    simp only [ψ, Derivation.leibniz, D_num, P_u, P_w, P_z, go, om, om', ex, ey, X, smul_eq_mul, map_add, map_sub, map_neg,
      map_mul, map_zero, look_num, look_u, look_w, look_z, mul_zero, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, conjTranspose_zero, neg_zero, r0, r1, r2, r3, zero_mul,
      Complex.real_smul, q]
  · linear_combination -((pauli v 0 0 * star (x.G 1 0) + pauli v 0 1 * star (x.G 1 1)) * x.z 1) * det + (1 / 2 * x.G 1 1 * t) * I2
  · linear_combination -((pauli v 1 0 * star (x.G 1 0) + pauli v 1 1 * star (x.G 1 1)) * x.z 1) * det - (1 / 2 * x.G 1 0 * t) * I2
  · linear_combination (1 / 2 * (x.G 1 0 * pauli v 0 1 + x.G 1 1 * pauli v 1 1) * x.z 1) * det' - (1 / 4 * star (x.G 1 0) * t) * I2
  · linear_combination -(1 / 2 * (x.G 1 0 * pauli v 0 0 + x.G 1 1 * pauli v 1 0) * x.z 1) * det' - (1 / 4 * star (x.G 1 1) * t) * I2

theorem spins (h : Skew 3) (s : Fin 2 ⊕ Fin 2) : L h (ψ s) + act (exchange (-1) (0, h)) ψ s = 0 := by
  have tr := gen_trace h
  refine look_ext fun x => ?_
  rw [map_add, look_act, map_zero, exchange_apply]
  rcases s with a | a <;> revert a <;> refine pair ?_ ?_ <;>
    simp only [ψ, Derivation.leibniz, D_num, L_u, L_w, L_z, smul_eq_mul, map_add, map_neg, map_mul, map_zero, look_num, look_u,
      look_w, look_z, mul_zero, zero_add, add_zero, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, conjTranspose_apply, smul_zero, zero_mul, tr, star_neg] <;>
    ring

/-- **A timeless state.** The state obeys all constraints. -/
theorem obeys : Obeys (-1) (p α ε) l ψ := ⟨fun _ s => steps α ε _ s, fun _ _ s => spins _ s⟩

/-- At every reading the excitation can be found in each of the two parts. -/
theorem both (x : Place) : (∃ a, look x (ψ (.inl a)) ≠ 0) ∧ ∃ b, look x (ψ (.inr b)) ≠ 0 := by
  have zp : (x.z 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (up x).ne'
  have row : x.G 1 1 ≠ 0 ∨ x.G 1 0 ≠ 0 := by
    by_contra h
    push_neg at h
    have := x.det
    rw [h.1, h.2] at this
    simp at this
  rcases row with h | h
  · exact ⟨⟨0, by simpa [ψ] using ⟨h, (up x).ne'⟩⟩, ⟨1, by simpa [ψ] using ⟨h, (up x).ne'⟩⟩⟩
  · exact ⟨⟨1, by simpa [ψ] using ⟨h, (up x).ne'⟩⟩, ⟨0, by simpa [ψ] using ⟨h, (up x).ne'⟩⟩⟩

/-- **Time still passes.** An observer in free fall moves along a direction v
    without turning. If v is not a light ray, the state changes along v at
    every reading. -/
theorem moves (v : Fin 4 → ℝ) (hv : form v v ≠ 0) (x : Place) : ∃ a, look x (P α ε v (ψ (.inl a))) ≠ 0 := by
  by_contra none
  push_neg at none
  obtain ⟨-, b, hb⟩ := both x
  have e : ∀ a, pauli v a 0 * look x (ψ (.inr 0)) + pauli v a 1 * look x (ψ (.inr 1)) = 0 := fun a => by
    have h := congrArg (look x) (steps α ε v (.inl a))
    rw [map_add, none a, zero_add, look_act, map_zero, exchange_apply] at h
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, map_zero, Matrix.zero_apply, zero_mul, sub_zero, zero_add] at h
    simpa [ψ] using h
  have det : pauli v 0 0 * pauli v 1 1 - pauli v 0 1 * pauli v 1 0 = ((form v v : ℝ) : ℂ) := by
    rw [form_four]
    simp only [pauli, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.ofReal_sub, Complex.ofReal_mul]
    linear_combination (v 2 * v 2 : ℂ) * Complex.I_mul_I
  have ne : ((form v v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have z0 : look x (ψ (.inr 0)) = 0 := (mul_eq_zero.mp (by
    rw [← det]; linear_combination pauli v 1 1 * e 0 - pauli v 0 1 * e 1)).resolve_left ne
  have z1 : look x (ψ (.inr 1)) = 0 := (mul_eq_zero.mp (by
    rw [← det]; linear_combination pauli v 0 0 * e 1 - pauli v 1 0 * e 0)).resolve_left ne
  fin_cases b
  · exact hb z0
  · exact hb z1

#print axioms obeys
#print axioms both
#print axioms moves
end Kept
