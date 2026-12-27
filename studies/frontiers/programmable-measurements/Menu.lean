import Frontiers.programmable_measurements.Main

/-! A single processor can support a finite menu of processors of
different sizes. Only the contents of the quantum program select the
block. There is no classical setting supplied to the measuring device. -/
namespace ProgMenu
open Matrix ProgMeas Finset
open scoped ComplexOrder Kronecker MatrixOrder
noncomputable section

variable {K P A : Type*} [DecidableEq K] {N : K → Type*}

theorem adjoint (D : ∀ k, Mat (N k)) :
    (blockDiagonal' D)ᴴ = blockDiagonal' (fun k => (D k)ᴴ) := by
  ext ⟨k,i⟩ ⟨l,j⟩
  rw [conjTranspose_apply]
  by_cases e : k = l
  · subst l
    simp [blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm e),blockDiagonal'_apply_ne _ _ _ e,star_zero]

variable [Fintype K] [∀ k, Fintype (N k)]

theorem positive {D : ∀ k, Mat (N k)} (h : ∀ k, (D k).PosSemidef) :
    (blockDiagonal' D).PosSemidef := by
  classical
  have gram (k : K) : ∃ B, D k = Bᴴ * B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h k).nonneg
  choose B hb using gram
  suffices e : blockDiagonal' D = (blockDiagonal' B)ᴴ * blockDiagonal' B from
    e.symm ▸ posSemidef_conjTranspose_mul_self _
  rw [adjoint,← blockDiagonal'_mul, show D = fun k => (B k)ᴴ * B k from funext hb]

theorem trace_rename [Fintype P] [Fintype A] (e : P ≃ A) (X : Mat A) :
    (X.submatrix e e).trace = X.trace := Equiv.sum_comp e fun i => X i i

variable [Fintype P] [DecidableEq P] [∀ k, DecidableEq (N k)] {m : ℕ}

def menu (e : P ≃ (Σ k, N k)) (T : ∀ k, Fin m → Mat (N k)) (j : Fin m) : Mat P :=
  (blockDiagonal' (fun k => T k j)).submatrix e e

theorem valid (e : P ≃ (Σ k, N k)) {T : ∀ k, Fin m → Mat (N k)}
    (h : ∀ k, IsPOVM (T k)) : IsPOVM (menu e T) := by
  refine ⟨fun j => (positive (fun k => (h k).1 j)).submatrix _, ?_⟩
  have total : ∑ j, blockDiagonal' (fun k => T k j) = 1 := by
    ext ⟨k,i⟩ ⟨l,r⟩
    rw [Matrix.sum_apply]
    by_cases c : k = l
    · subst l
      simp only [blockDiagonal'_apply_eq, ← Matrix.sum_apply,(h k).2,
        Matrix.one_apply,Sigma.mk.inj_iff,heq_eq_eq,true_and]
    · simp [blockDiagonal'_apply_ne _ _ _ c,c]
  rw [← Matrix.submatrix_one_equiv e, ← total]
  ext i j
  simp only [menu, Matrix.sum_apply,Matrix.submatrix_apply]

def selected (e : P ≃ (Σ k, N k)) (k : K) (σ : Mat (N k)) : Mat P :=
  (blockDiagonal' (Pi.single (M := fun j => Mat (N j)) k σ)).submatrix e e

theorem state (e : P ≃ (Σ k, N k)) (k : K) {σ : Mat (N k)} (h : IsState σ) :
    IsState (selected e k σ) := by
  constructor
  · apply PosSemidef.submatrix
    apply positive
    intro j
    by_cases a : j = k
    · subst j
      rw [Pi.single_eq_same]
      exact h.1
    · rw [Pi.single_eq_of_ne a]
      exact PosSemidef.zero
  · rw [selected,trace_rename,trace_blockDiagonal',Finset.sum_eq_single k]
    · rw [Pi.single_eq_same,h.2]
    · intro j _ a
      rw [Pi.single_eq_of_ne a,trace_zero]
    · simp

def joint (A : Type*) (e : P ≃ (Σ k, N k)) : A × P ≃ Σ k, A × N k where
  toFun x := ⟨(e x.2).1,x.1,(e x.2).2⟩
  invFun y := (y.2.1,e.symm ⟨y.1,y.2.2⟩)
  left_inv x := by simp
  right_inv y := by
    rcases y with ⟨k,a,p⟩
    exact congrArg (fun w : Σ k, N k => (⟨w.1,a,w.2⟩ : Σ k, A × N k))
      (e.apply_symm_apply ⟨k,p⟩)

omit [Fintype K] [∀ k, Fintype (N k)] [Fintype P] [DecidableEq P] [∀ k, DecidableEq (N k)] in
theorem pair (e : P ≃ (Σ k, N k)) (ρ : Mat A) (D : ∀ k, Mat (N k)) :
    ρ ⊗ₖ (blockDiagonal' D).submatrix e e =
    (blockDiagonal' (fun k => ρ ⊗ₖ D k)).submatrix (joint A e) (joint A e) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [kronecker_apply,submatrix_apply,joint,Equiv.coe_fn_mk]
  cases e i with | mk k r =>
    cases e j with | mk l t =>
      by_cases u : k = l
      · subst l
        rw [blockDiagonal'_apply_eq,blockDiagonal'_apply_eq,kronecker_apply]
      · rw [blockDiagonal'_apply_ne _ _ _ u,blockDiagonal'_apply_ne _ _ _ u,mul_zero]

variable [Fintype A]

omit [DecidableEq P] [∀ k, DecidableEq (N k)] in
theorem probability (e : P ≃ (Σ k, N k)) (T : ∀ k, Fin m → Mat (A × N k))
    (ρ : Mat A) (k : K) (σ : Mat (N k)) (j : Fin m) :
    (menu (joint A e) T j * (ρ ⊗ₖ selected e k σ)).trace = (T k j * (ρ ⊗ₖ σ)).trace := by
  rw [menu,selected,pair,Matrix.submatrix_mul_equiv,trace_rename,← blockDiagonal'_mul,
    trace_blockDiagonal',Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]
  · intro i _ ne
    rw [Pi.single_eq_of_ne ne,kronecker_zero,Matrix.mul_zero,trace_zero]
  · simp

end
end ProgMenu
