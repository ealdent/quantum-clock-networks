import Arrow

/- A control. Three readings, every pair of them related by an interaction
   of the parts, and still no order. The three relations use the three axes
   of a two-level part, and a frame on the parts turns the axes round. -/
namespace Axes
open Matrix NormedSpace Emerge Arrow
open scoped Kronecker Matrix.Norms.Operator

/-- A frame that carries X to Y, Y to Z and Z to X. -/
noncomputable def cycle : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 - Complex.I)/2, (-1 - Complex.I)/2; (1 - Complex.I)/2, (1 + Complex.I)/2]

theorem cycle_unitary : cycle ∈ unitaryGroup (Fin 2) ℂ := by
  have two : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofReal 2
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycle, Matrix.mul_apply, Fin.sum_univ_two, two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> norm_num

theorem cycle_px : cycle * px = py * cycle := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycle, px, py, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

theorem cycle_py : cycle * py = pz * cycle := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycle, pz, py, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

theorem cycle_pz : cycle * pz = px * cycle := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycle, px, pz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf

/-- The same frame on both parts. -/
noncomputable def both : unitaryGroup Two ℂ := ⟨cycle ⊗ₖ cycle, by
  have h : cycle * star cycle = 1 := mem_unitaryGroup_iff.mp cycle_unitary
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← star_eq_conjTranspose, h, one_kronecker_one]⟩

theorem both_local : both ∈ locals (Fin 2) (Fin 2) :=
  ⟨cycle, cycle_unitary, cycle, cycle_unitary, rfl⟩

/-- It turns the strengths round. -/
theorem both_coupling (a b c : ℝ) :
    (both : Op) * coupling a b c = coupling c a b * (both : Op) := by
  have k : ∀ p q : Matrix (Fin 2) (Fin 2) ℂ, cycle * p = q * cycle →
      (cycle ⊗ₖ cycle) * (p ⊗ₖ p) = (q ⊗ₖ q) * (cycle ⊗ₖ cycle) := by
    intro p q h
    rw [← Matrix.mul_kronecker_mul, h, Matrix.mul_kronecker_mul]
  show (cycle ⊗ₖ cycle) * _ = _ * (cycle ⊗ₖ cycle)
  simp only [coupling, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    k _ _ cycle_px, k _ _ cycle_py, k _ _ cycle_pz]
  abel

theorem both_law (a b c s : ℝ) : law (coupling_hermitian c a b) s =
    both * law (coupling_hermitian a b c) s * both⁻¹ := by
  apply Subtype.ext
  let u : Opˣ := ⟨both, star (both : Op), mem_unitaryGroup_iff.mp both.2,
    mem_unitaryGroup_iff'.mp both.2⟩
  have := exp_units_conj ℝ u (s • ((-Complex.I) • coupling a b c))
  show turn (coupling c a b) s = (both : Op) * turn (coupling a b c) s * star (both : Op)
  unfold turn
  refine Eq.trans ?_ this
  congr 1
  show _ = (both : Op) * (s • ((-Complex.I) • coupling a b c)) * star (both : Op)
  rw [Matrix.mul_smul, Matrix.mul_smul, both_coupling, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc, mem_unitaryGroup_iff.mp both.2, Matrix.mul_one]

/-- Three readings, one for each axis. -/
noncomputable def world (s : ℝ) : Fin 3 → unitaryGroup Two ℂ :=
  ![law (coupling_hermitian 1 0 0) s, law (coupling_hermitian 0 1 0) s,
    law (coupling_hermitian 0 0 1) s]

theorem world_symmetry (s : ℝ) :
    Order.Symmetry (locals (Fin 2) (Fin 2)) (world s) (finRotate 3) := by
  refine ⟨fun _ => both, fun _ => both_local, both⁻¹, fun k => ?_⟩
  fin_cases k
  · exact both_law 1 0 0 s
  · exact both_law 0 1 0 s
  · exact both_law 0 0 1 s

/-- **Interaction without an order.** No rule puts these three readings in
    order, and none says that one of them lies between the others unless it
    says so of each. -/
theorem no_order (s : ℝ) :
    (∀ R : Order.Rule (locals (Fin 2) (Fin 2)) (Fin 3),
      ¬ IsStrictTotalOrder (Fin 3) (R.rel (world s))) ∧
    (∀ R : Order.Rule3 (locals (Fin 2) (Fin 2)) (Fin 3),
      (R.rel (world s) 0 1 2 ↔ R.rel (world s) 1 2 0) ∧
      (R.rel (world s) 1 2 0 ↔ R.rel (world s) 2 0 1)) := by
  constructor
  · intro R h
    have := Order.rigid_order (R.rel (world s)) (finRotate 3) fun l k =>
      R.fixed (world_symmetry s) l k
    have := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) this
    simp at this
  · intro R
    have a := R.fixed (world_symmetry s) 0 1 2
    have b := R.fixed (world_symmetry s) 1 2 0
    exact ⟨a.symm, b.symm⟩

#print axioms cycle_unitary
#print axioms both_local
#print axioms both_coupling
#print axioms both_law
#print axioms world_symmetry
#print axioms no_order
end Axes
