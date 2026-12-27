import Mathlib.Data.Matrix.Block
import Orbits

/- From the constraint to the blocks. The clock has `m e` levels of
   energy `ε e` and the rest has `n e` levels of energy `-ε e`, for
   distinct numbers `ε e`. A vector of clock and rest is the matrix of
   its coefficients, clock level by level of the rest. The constraint
   without interaction adds the two energies. Its solutions are the
   matrices made of blocks, and the changes of basis of clock and of
   rest that commute with the two energies act on each block by a
   unitary on either side. -/
namespace Kernel
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m n : ι → ℕ) (ε : ι → ℝ)

/-- The energy of a part whose levels are grouped by `e`, with `k e`
    levels of energy `ε e`. -/
noncomputable def energy (k : ι → ℕ) (ε : ι → ℝ) : Matrix (Σ e, Fin (k e)) (Σ e, Fin (k e)) ℂ :=
  diagonal fun p => (ε p.1 : ℂ)

/-- The constraint without interaction, on the coefficients of a vector:
    clock energy plus energy of the rest. -/
noncomputable def constraint (Ψ : Matrix (Σ e, Fin (m e)) (Σ e, Fin (n e)) ℂ) :
    Matrix (Σ e, Fin (m e)) (Σ e, Fin (n e)) ℂ :=
  energy m ε * Ψ + Ψ * energy n (-ε)

omit [Fintype ι] in
/-- A matrix that vanishes between levels of different energies is made
    of blocks. -/
theorem blocks (hε : Function.Injective ε) (Φ : Matrix (Σ e, Fin (m e)) (Σ e, Fin (n e)) ℂ) :
    (∀ p q, ε p.1 ≠ ε q.1 → Φ p q = 0)
      ↔ ∃ A : ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ, Φ = blockDiagonal' A := by
  constructor
  · intro h
    refine ⟨blockDiag' Φ, ?_⟩
    ext ⟨e, i⟩ ⟨f, j⟩
    by_cases hef : e = f
    · subst hef
      rw [blockDiagonal'_apply_eq]
      rfl
    · rw [blockDiagonal'_apply_ne _ _ _ hef]
      exact h _ _ fun k => hef (hε k)
  · rintro ⟨A, rfl⟩ ⟨e, i⟩ ⟨f, j⟩ h
    exact blockDiagonal'_apply_ne _ _ _ fun k => h (congrArg ε k)

theorem constraint_apply (Ψ : Matrix (Σ e, Fin (m e)) (Σ e, Fin (n e)) ℂ)
    (p : Σ e, Fin (m e)) (q : Σ e, Fin (n e)) :
    constraint m n ε Ψ p q = ((ε p.1 : ℂ) - (ε q.1 : ℂ)) * Ψ p q := by
  simp only [constraint, energy, add_apply, diagonal_mul, mul_diagonal, Pi.neg_apply,
    Complex.ofReal_neg]
  ring

/-- **The physical vectors are the matrices made of blocks**, one block
    for each energy. -/
theorem physical_iff (hε : Function.Injective ε)
    (Ψ : Matrix (Σ e, Fin (m e)) (Σ e, Fin (n e)) ℂ) :
    constraint m n ε Ψ = 0
      ↔ ∃ A : ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ, Ψ = blockDiagonal' A := by
  rw [← blocks m n ε hε]
  constructor
  · intro h p q hpq
    have z := congrFun (congrFun h p) q
    rw [constraint_apply] at z
    rcases mul_eq_zero.mp z with z | z
    · exact absurd (by exact_mod_cast sub_eq_zero.mp z) hpq
    · exact z
  · intro h
    ext p q
    rw [constraint_apply]
    by_cases hpq : ε p.1 = ε q.1
    · simp [hpq]
    · simp [h p q hpq]

/-- **A change of basis commutes with the energy exactly when it is made
    of blocks.** -/
theorem commutes_iff (k : ι → ℕ) (hε : Function.Injective ε)
    (u : Matrix (Σ e, Fin (k e)) (Σ e, Fin (k e)) ℂ) :
    energy k ε * u = u * energy k ε
      ↔ ∃ U : ∀ e, Matrix (Fin (k e)) (Fin (k e)) ℂ, u = blockDiagonal' U := by
  rw [← blocks k k ε hε]
  constructor
  · intro h p q hpq
    have z := congrFun (congrFun h p) q
    simp only [energy, diagonal_mul, mul_diagonal] at z
    have z' : ((ε p.1 : ℂ) - (ε q.1 : ℂ)) * u p q = 0 := by
      rw [sub_mul, z, mul_comm, sub_self]
    rcases mul_eq_zero.mp z' with z' | z'
    · exact absurd (by exact_mod_cast sub_eq_zero.mp z') hpq
    · exact z'
  · intro h
    ext p q
    simp only [energy, diagonal_mul, mul_diagonal]
    by_cases hpq : ε p.1 = ε q.1
    · rw [hpq, mul_comm]
    · simp [h p q hpq]

/-- A matrix made of blocks is unitary exactly when every block is. -/
theorem unitary_blocks (k : ι → ℕ) (U : ∀ e, Matrix (Fin (k e)) (Fin (k e)) ℂ) :
    blockDiagonal' U ∈ unitaryGroup (Σ e, Fin (k e)) ℂ
      ↔ ∀ e, U e ∈ unitaryGroup (Fin (k e)) ℂ := by
  simp only [mem_unitaryGroup_iff, star_eq_conjTranspose]
  rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one,
    blockDiagonal'_inj]
  exact funext_iff

/-- The transpose of a unitary matrix is unitary. -/
theorem transpose_unitary {k : Type*} [Fintype k] [DecidableEq k] (V : Matrix k k ℂ)
    (h : V ∈ unitaryGroup k ℂ) : Vᵀ ∈ unitaryGroup k ℂ := by
  have h' : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp h
  have e : (Vᵀ)ᴴ = (Vᴴ)ᵀ := by
    ext i j
    rfl
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, e, ← transpose_mul, h', transpose_one]

/-- **The symmetries that respect the division act block by block.** A
    unitary on the clock and a unitary on the rest that commute with the
    two energies carry one physical vector to another exactly when the
    two differ, in every block, by a unitary on either side. -/
theorem local_iff (hε : Function.Injective ε) (A B : ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ) :
    (∃ u ∈ unitaryGroup (Σ e, Fin (m e)) ℂ, ∃ v ∈ unitaryGroup (Σ e, Fin (n e)) ℂ,
        energy m ε * u = u * energy m ε ∧ energy n (-ε) * v = v * energy n (-ε) ∧
        blockDiagonal' B = u * blockDiagonal' A * vᵀ) ↔ Orbits.Same m n A B := by
  have hε' : Function.Injective (-ε) := fun a b h => hε (neg_injective h)
  constructor
  · rintro ⟨u, hu, v, hv, cu, cv, e⟩
    obtain ⟨U, rfl⟩ := (commutes_iff ε m hε u).mp cu
    obtain ⟨V, rfl⟩ := (commutes_iff (-ε) n hε' v).mp cv
    rw [blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul,
      blockDiagonal'_inj] at e
    exact fun k => ⟨U k, (unitary_blocks m U).mp hu k, (V k)ᵀ,
      transpose_unitary _ ((unitary_blocks n V).mp hv k), congrFun e k⟩
  · intro h
    choose U hU V hV e using h
    refine ⟨blockDiagonal' U, (unitary_blocks m U).mpr hU, blockDiagonal' fun k => (V k)ᵀ,
      (unitary_blocks n _).mpr fun k => transpose_unitary _ (hV k),
      (commutes_iff ε m hε _).mpr ⟨U, rfl⟩, (commutes_iff (-ε) n hε' _).mpr ⟨_, rfl⟩, ?_⟩
    rw [blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
    congr 1
    funext k
    rw [transpose_transpose, e k]

/-- The squared length of a physical vector is the sum of the weights of
    its blocks. -/
theorem length (A : ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ) :
    ∑ p, ∑ q, ‖blockDiagonal' A p q‖ ^ 2 = ∑ e, Schmidt.weight (A e) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold Schmidt.weight
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single e]
  · simp
  · intro f _ hf
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hf)]
    simp
  · simp

#print axioms blocks
#print axioms constraint_apply
#print axioms physical_iff
#print axioms commutes_iff
#print axioms unitary_blocks
#print axioms transpose_unitary
#print axioms local_iff
#print axioms length
end Kernel
