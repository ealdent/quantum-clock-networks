import ClockFlow.BypassMinus

/-! An occupied basis label means the corresponding row of the
density is nonzero. No diagonal assumption is made on that state. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {I D J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U V A B R : Operator I} {i j : I} {e : D → I → ℂ} {u v p : I → ℂ}

def occupied (R : Operator I) (i : I) := ∃ k, R i k≠0

def same (e : D → I → ℂ) (i j : I) := ∀ l, e l i=e l j

theorem entries :
    A ∈ symmetries (charges e) ↔ ∀ i j, A i j≠0 → same e i j := by
  constructor
  · intro h i j n l
    exact diagonal_test.mp (central_iff.mp h _ ⟨l,Or.inl rfl⟩).symm i j n
  intro h
  rintro _ ⟨l,rfl|rfl⟩
  · exact (diagonal_test.mpr (fun i j n => h i j n l)).symm
  rw [charges,diagonal_conjTranspose]
  exact (diagonal_test.mpr (fun i j n => congrArg star (h i j n l))).symm

theorem one_link (q : same e i j) :
    (single i j 1 : Operator I) ∈ symmetries (charges e) := by
  apply entries.mpr
  intro a b h
  by_cases x : i=a
  · subst a
    by_cases y : j=b
    · subst b
      exact q
    simp [y] at h
  simp [x] at h

theorem here_diag (e : D → I → ℂ) (u : I → ℂ) :
    diagonal u ∈ symmetries (charges e) := by
  refine entries.mpr fun i j n l => ?_
  by_cases x : i=j
  · rw [x]
  exact (n (diagonal_apply_ne _ x)).elim

theorem diag_allowed (e : D → I → ℂ) (k : ∀ i, ‖u i‖=1) :
    allowed (charges e) (diagonal u) := by
  refine allowed_iff.mpr ⟨?_,here_diag _ _⟩
  have m : (diagonal u)ᴴ*diagonal u=1 := by
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    ext i j : 1
    by_cases t : i=j
    · subst j
      rw [diagonal_apply_eq,one_apply_eq]
      change conj (u i)*u i=1
      rw [← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq,k,one_pow,Complex.ofReal_one]
    rw [diagonal_apply_ne _ t,one_apply_ne t]
  exact unitary.mem_iff.mpr ⟨m,Matrix.mul_eq_one_comm.mp m⟩

end ClockFlow.Shifts
