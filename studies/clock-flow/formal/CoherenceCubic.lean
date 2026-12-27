import ClockFlow.CoherenceClocks

/-! The difference between a projection and its reflection has a
cubic relation when the compression has constant squared length. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}
variable {m a b t : ℝ}

omit [DecidableEq I] in
theorem difference_cubic (e : IsStarProjection E) (f : IsStarProjection A)
    (h : E*A*E=t • E) (g : A*E*A=t • A) :
    (E-A)*(E-A)*(E-A)=(1-t) • (E-A) := by
  have u := show E*E=E from e.isIdempotentElem
  have v := show A*A=A from f.isIdempotentElem
  simp only [Matrix.sub_mul,Matrix.mul_sub,u,v,h,g]
  rw [Matrix.mul_assoc E A A,v,Matrix.mul_assoc A E E,u]
  module

omit [DecidableEq I] in
theorem scaled_cubic (h : A*A*A=t^2 • A) (n : t≠0) :
    (t⁻¹ • A)*(t⁻¹ • A)*(t⁻¹ • A)=t⁻¹ • A := by
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,h]
  congr 1
  field_simp

omit [DecidableEq I] in
theorem norm_one (a : A.IsHermitian) (k : A*A*A=A) : IsStarProjection (A*A) := by
  refine ⟨?_,?_⟩
  · change A*A*(A*A)=A*A
    rw [← Matrix.mul_assoc,k]
  change (A*A)ᴴ=A*A
  rw [conjTranspose_mul,a.eq]

theorem signed_bounds (a : A.IsHermitian) (k : A*A ≤ 1) : 0 ≤ 1+A := by
  have h := (posSemidef_conjTranspose_mul_self (1+A)).nonneg
  rw [conjTranspose_add,conjTranspose_one,a.eq,Matrix.add_mul,Matrix.one_mul,
    Matrix.mul_add,Matrix.mul_one] at h
  have q := add_nonneg h (sub_nonneg.mpr k)
  have d : (1 + A + (A + A * A)) + (1 - A * A)=(1+A)+(1+A) := by abel
  rw [d] at q
  convert smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) q using 1
  module

def fromSign (A : Operator I) := (1/2:ℝ) • (1+A)

theorem usable (a : A.IsHermitian) (k : A*A*A=A) : effect (fromSign A) := by
  have c := (norm_one a k).le_one
  refine ⟨smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (signed_bounds a c),?_⟩
  have h := signed_bounds (A:=-A) (by rw [IsHermitian,conjTranspose_neg,a.eq])
    (by rwa [neg_mul_neg])
  rw [← sub_nonneg,fromSign]
  convert smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) h using 1
  module

end ClockFlow.Coherence
