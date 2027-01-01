import SplitEnergyDiagonal

/-! # Finite occupation cutoffs and Gram-symmetric compressions -/
noncomputable section
namespace ADM.SplitWick.FiniteCut
open Grid MvPolynomial
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2200
variable {β κ : Type}

open scoped Classical

/-- Orthogonal projection onto the indicated monomial occupations. -/
def proj (I : Finset ((β × κ) →₀ ℕ)) : Op β κ :=
  Energy.diagonal (fun n => if n ∈ I then 1 else 0)

variable {I : Finset ((β × κ) →₀ ℕ)} {u : Poly β κ}

theorem coeff_proj (I : Finset ((β × κ) →₀ ℕ)) (u : Poly β κ) (m : (β × κ) →₀ ℕ) :
    coeff m (proj I u) = if m ∈ I then coeff m u else 0 := by
  rw [proj,Energy.coeff_diagonal]
  split <;> simp

theorem proj_support (I : Finset ((β × κ) →₀ ℕ)) (u : Poly β κ) :
    (proj I u).support ⊆ I := by
  intro m hm
  by_contra h
  exact mem_support_iff.mp hm (by rw [coeff_proj,if_neg h])

theorem proj_on (hu : u.support ⊆ I) : proj I u = u := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_proj]
  split
  · rfl
  · rename_i hm
    exact (notMem_support_iff.mp (fun h => hm (hu h))).symm

theorem proj_idempotent (I : Finset ((β × κ) →₀ ℕ)) : proj I * proj I = proj I := by
  apply LinearMap.ext
  intro u
  exact proj_on (proj_support I u)

theorem proj_symm (I : Finset ((β × κ) →₀ ℕ)) (u v : Poly β κ) :
    gram (proj I u) v = gram u (proj I v) := Energy.diagonal_symm _ _ _

def compress (I : Finset ((β × κ) →₀ ℕ)) (A : Op β κ) : Op β κ := proj I * A * proj I

theorem compress_apply (I : Finset ((β × κ) →₀ ℕ)) (A : Op β κ) (u : Poly β κ) :
    compress I A u = proj I (A (proj I u)) := rfl

theorem compress_on {A : Op β κ} (hu : u.support ⊆ I) (hv : (A u).support ⊆ I) :
    compress I A u = A u := by rw [compress_apply,proj_on hu,proj_on hv]

theorem compress_symm (I : Finset ((β × κ) →₀ ℕ)) {A : Op β κ}
    (ha : ∀ p q, gram (A p) q = gram p (A q)) (u v : Poly β κ) :
    gram (compress I A u) v = gram u (compress I A v) := by
  rw [compress_apply,compress_apply,proj_symm,ha,proj_symm]

theorem symmetric (I : ℕ → Finset ((β × κ) →₀ ℕ)) {A : ℕ → Op β κ} (hA : Energy.Symmetric A) :
    Energy.Symmetric (fun j => compress (I j) (A j)) :=
  fun j => compress_symm (I j) (hA j)

#print axioms proj
#print axioms coeff_proj
#print axioms proj_support
#print axioms proj_on
#print axioms proj_idempotent
#print axioms proj_symm
#print axioms compress
#print axioms compress_apply
#print axioms compress_on
#print axioms compress_symm
#print axioms symmetric
end ADM.SplitWick.FiniteCut
