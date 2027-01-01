import ClockFlow.PairPivot
import ClockFlow.FluxRay

/-! All single-coordinate phases are available. The other
allowed gates are specified by a fixed list or predicate. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]

structure Kit (I : Type*) [DecidableEq I] [Fintype I] where
  allows : Local I → Prop
  valid : ∀ U, allows U → Reversible U

def mask (i : I) (z : ℂ) : Local I :=
  diagonal fun j => if j=i then z else 1

def basic (C : Kit I) (U : Local I) := C.allows U ∨ C.allows Uᴴ

inductive Made (C : Kit I) : Local I → Prop where
  | one : Made C 1
  | phase (i : I) {z : ℂ} : Complex.normSq z = 1 → Made C (mask i z)
  | device {U : Local I} : basic C U → Made C U
  | mul {U V : Local I} : Made C U → Made C V → Made C (U*V)

variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

omit [Fintype I] in
theorem mask_adj (i : I) (z : ℂ) : (mask i z)ᴴ = mask i (conj z) := by
  ext x y : 1
  by_cases h : x=y
  · subst y
    by_cases k : x=i <;> simp [mask,k]
  simp [mask,h,Ne.symm h]

theorem mask_unit (i : I) (k : Complex.normSq z=1) : Reversible (mask i z) := by
  have h : (mask i z)ᴴ * mask i z = 1 := by
    ext x y : 1
    rw [mask_adj,mask,mask,diagonal_mul]
    by_cases u : x=y
    · subst y
      by_cases b : x=i <;> simp [b,← Complex.normSq_eq_conj_mul_self,k]
    simp [u]
  exact ⟨h,Matrix.mul_eq_one_comm.mp h⟩

theorem basic.adj (a : basic C U) : basic C Uᴴ := by
  simp only [basic,conjTranspose_conjTranspose] at *
  exact a.symm

theorem basic.unit (a : basic C U) : Reversible U := by
  rcases a with h|h
  · exact C.valid U h
  simpa only [conjTranspose_conjTranspose] using rev_adjoint (C.valid _ h)

theorem Made.unit (a : Made C U) : Reversible U := by
  induction a with
  | one => exact rev_one
  | phase i h => exact mask_unit i h
  | device h => exact h.unit
  | mul _ _ h k => exact rev_mul h k

theorem Made.adj (a : Made C U) : Made C Uᴴ := by
  induction a with
  | one => rw [conjTranspose_one]; exact .one
  | phase i h => rw [mask_adj]; exact .phase i (by rw [Complex.normSq_conj,h])
  | device h => exact .device h.adj
  | mul _ _ h k => rw [conjTranspose_mul]; exact k.mul h

end ClockFlow.Mixing
