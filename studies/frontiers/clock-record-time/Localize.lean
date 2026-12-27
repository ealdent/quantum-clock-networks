import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The columns of an amplitude matrix are the memory vectors for each
exterior index. Uᴴ U uses the transposed convention for the exterior
density. Equality of reductions is unchanged by simultaneous transpose. -/
namespace MemoryRecord
open Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {M E : Type*} [Fintype M]

/-- The four pure conditional vectors have coefficient matrices
U, V, (U+V)/√2 and (U+iV)/√2. Equal exterior densities, written
without denominators, give these identities. -/
structure Blind (U V : Matrix M E ℂ) : Prop where
  same : Uᴴ * U = Vᴴ * V
  re : (U+V)ᴴ * (U+V) = Uᴴ * U + Vᴴ * V
  im : (U+Complex.I • V)ᴴ * (U+Complex.I • V) = Uᴴ * U + Vᴴ * V

omit [Fintype M] in
theorem both_parts {A B : Matrix M E ℂ} (h : A+B=0)
    (k : Complex.I • A - Complex.I • B = 0) : A = 0 := by
  have e : A = B := by
    apply smul_right_injective _ Complex.I_ne_zero
    exact sub_eq_zero.mp k
  ext i j
  have he := congrArg (fun m => m i j) h
  simp only [← e, Matrix.add_apply, Matrix.zero_apply] at he
  exact (add_self_eq_zero.mp he)

theorem cross {U V : Matrix M E ℂ} (h : Blind U V) : Uᴴ * V = 0 := by
  have r := h.re
  have i := h.im
  simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add] at r
  simp only [conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.mul_add] at i
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at i
  simp only [Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg,
    one_smul, neg_smul] at i
  apply both_parts (B := Vᴴ * U)
  · exact add_left_cancel (a := Uᴴ*U + Vᴴ*V) (by rw [add_zero]; exact Eq.trans (by abel) r)
  · exact add_left_cancel (a := Uᴴ*U + Vᴴ*V) (by rw [add_zero]; exact Eq.trans (by abel) i)

theorem disjoint_states [Fintype E] {U V : Matrix M E ℂ} (h : Blind U V) :
    U * Uᴴ * (V * Vᴴ) = 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, cross h, Matrix.zero_mul, Matrix.mul_zero]

theorem size [Fintype E] {U V : Matrix M E ℂ} (h : Blind U V) :
    2 * (Uᴴ * U).rank ≤ Fintype.card M := by
  have hker : LinearMap.range V.mulVecLin ≤ LinearMap.ker Uᴴ.mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, cross h]
    simp
  have e := Submodule.finrank_mono hker
  have eq := LinearMap.finrank_range_add_finrank_ker Uᴴ.mulVecLin
  rw [Module.finrank_pi] at eq
  have q : Uᴴ.rank + V.rank ≤ Fintype.card M := (Nat.add_le_add_left e _).trans_eq eq
  have same : U.rank = V.rank := by
    simpa only [rank_conjTranspose_mul_self] using congrArg Matrix.rank h.same
  rw [rank_conjTranspose, ← same, ← two_mul] at q
  rwa [rank_conjTranspose_mul_self]

def vec (U : Matrix M E ℂ) (i : E) : EuclideanSpace ℂ M := WithLp.toLp 2 fun m => U m i

theorem orthogonal {U V : Matrix M E ℂ} (h : Uᴴ * V = 0) (i j : E) :
    ⟪vec U i, vec V j⟫_ℂ = 0 := by
  have e := congrArg (fun A => A i j) h
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.zero_apply] using e

theorem span_test {D : Type*} (f : D → EuclideanSpace ℂ M) (v : EuclideanSpace ℂ M)
    (h : ∀ i, ⟪f i, v⟫_ℂ = 0) : v ∈ (Submodule.span ℂ (Set.range f))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨i,rfl⟩ := hu; exact h i
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

theorem decoder {U V : Matrix M E ℂ} (h : Blind U V) :
    ∃ P : Submodule ℂ (EuclideanSpace ℂ M),
      (∀ i, P.starProjection (vec U i) = vec U i) ∧
      (∀ i, P.starProjection (vec V i) = 0) := by
  let P := Submodule.span ℂ (Set.range (vec U))
  refine ⟨P, fun i => Submodule.starProjection_eq_self_iff.mpr
    (Submodule.subset_span (Set.mem_range_self i)), fun i => ?_⟩
  exact (P.starProjection_apply_eq_zero_iff).mpr
    (span_test _ _ (fun j => orthogonal (cross h) j i))

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- Equality on every superposition gives equality of all pairwise
matrix elements. The inputs need not be finite dimensional. -/
theorem polarize (A B C D : X →ₗ[ℂ] Matrix M E ℂ)
    (h : ∀ x, (A x)ᴴ * B x = (C x)ᴴ * D x) (x y : X) :
    (A x)ᴴ * B y = (C x)ᴴ * D y := by
  have r := h (x+y)
  have i := h (x + Complex.I • y)
  simp only [map_add, map_smul, conjTranspose_add, conjTranspose_smul, Matrix.add_mul,
    Matrix.mul_add] at r i
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at i
  simp only [Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    neg_smul] at i
  rw [h x, h y] at r i
  apply sub_eq_zero.mp
  apply both_parts (B := (A y)ᴴ * B x - (C y)ᴴ * D x)
  · apply add_left_cancel (a := (C x)ᴴ * D x + (C y)ᴴ * D x + ((C x)ᴴ * D y + (C y)ᴴ * D y))
    rw [add_zero]
    exact Eq.trans (by abel) r
  · rw [smul_sub, smul_sub]
    apply add_left_cancel (a := (C x)ᴴ * D x + -(Complex.I • ((C y)ᴴ * D x)) +
      (Complex.I • ((C x)ᴴ * D y) + (C y)ᴴ * D y))
    rw [add_zero]
    exact Eq.trans (by abel) i

theorem between {A B : X →ₗ[ℂ] Matrix M E ℂ} (same : ∀ x, Blind (A x) (B x)) (x y : X) :
    (A x)ᴴ * B y = 0 ∧ (A x)ᴴ * A y = (B x)ᴴ * B y := by
  refine ⟨?_, polarize A A B B (fun z => (same z).same) x y⟩
  simpa using polarize A B 0 0 (fun z => by simp [cross (same z)]) x y

/-- One decoder acting only on M works for every input. No choice of
measurement conditioned on the unknown input vector is needed. -/
theorem universal {A B : X →ₗ[ℂ] Matrix M E ℂ} (same : ∀ x, Blind (A x) (B x)) :
    ∃ P : Submodule ℂ (EuclideanSpace ℂ M), ∀ x i,
       P.starProjection (vec (A x) i) = vec (A x) i ∧
       P.starProjection (vec (B x) i) = 0 := by
  let f (p : X × E) := vec (A p.1) p.2
  let P := Submodule.span ℂ (Set.range f)
  refine ⟨P, fun x i => ⟨Submodule.starProjection_eq_self_iff.mpr
    (Submodule.subset_span ⟨(x,i), rfl⟩), ?_⟩⟩
  exact (P.starProjection_apply_eq_zero_iff).mpr (span_test f _
    (fun p => orthogonal (between same p.1 x).1 p.2 i))

/-- For any finite list of inputs the two blocks of coefficients have
identical Gram matrices and mutually orthogonal ranges. -/
def block {L : Type*} (A : X →ₗ[ℂ] Matrix M E ℂ) (xs : L → X) : Matrix M (L × E) ℂ :=
  Matrix.of fun m p => A (xs p.1) m p.2

theorem blocks {L : Type*} {A B : X →ₗ[ℂ] Matrix M E ℂ} (same : ∀ x, Blind (A x) (B x))
    (xs : L → X) : (block A xs)ᴴ * block B xs = 0 ∧
      (block A xs)ᴴ * block A xs = (block B xs)ᴴ * block B xs := by
  constructor
  · ext i j
    exact congrArg (fun T => T i.2 j.2) (between same (xs i.1) (xs j.1)).1
  · ext i j
    exact congrArg (fun T => T i.2 j.2) (between same (xs i.1) (xs j.1)).2

section Three
abbrev Q := Matrix (Fin 2) (Fin 2) ℂ

/-- A maximally entangled pair and the same pair with opposite imaginary
phases. Both matrices are scaled by √2, so their squared norm is two. -/
def hidden : Q := Matrix.diagonal ![Complex.I, -Complex.I]

/-- The real superposition alone is insufficient. The two orthogonal
vectors and their normalized sum have identical reductions on BOTH
sides, while the extra imaginary test fails. -/
theorem three :
    (1 : Q)ᴴ * 1 = (1 : Q) ∧ (hiddenᴴ * hidden) = 1 ∧ hidden * hiddenᴴ = 1 ∧
    (1 + hidden)ᴴ * (1 + hidden) = (1 : Q) + 1 ∧
    (1 + hidden) * (1 + hidden)ᴴ = (1 : Q) + 1 ∧
    Matrix.trace ((1 : Q)ᴴ * hidden) = 0 ∧ ¬ Blind (1 : Q) hidden := by
  have h : hiddenᴴ = -hidden := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hidden]
  have sq : hidden * hidden = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [hidden, mul_apply, Fin.sum_univ_two, diagonal_apply, Matrix.one_apply,
        Complex.I_mul_I]
  refine ⟨by simp, by simp [h, sq], by simp [h, sq], ?_, ?_, ?_, ?_⟩
  · simp [h, Matrix.add_mul, Matrix.mul_add, sq]
    abel
  · simp [h, Matrix.add_mul, Matrix.mul_add, sq]
    abel
  · simp [hidden, trace, Fin.sum_univ_two]
  · intro four
    have e := congrArg (fun T => T 0 0) (cross four)
    simp [hidden] at e

end Three

end
end MemoryRecord
