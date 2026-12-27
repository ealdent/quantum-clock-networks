import ClockFlow.RecallForm
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The square root of a positive contraction lies between that
contraction and identity. Trace inequalities use ordinary matrix order. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}

abbrev effect (A : Operator I) := A ∈ Set.Icc 0 1
def mass (R : Operator I) := (trace R).re

omit [DecidableEq I] in
theorem sandwich (a : 0 ≤ A) (M : Operator I) : 0 ≤ pairing M (A*M) := by
  rw [pairing,← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp
    ((nonneg_iff_posSemidef.mp a).conjTranspose_mul_mul_same M).trace_nonneg).1

omit [DecidableEq I] in
theorem monotone_pair (h : A ≤ B) (M : Operator I) : pairing M (A*M) ≤ pairing M (B*M) := by
  have n := sandwich (sub_nonneg.mpr h) M
  rwa [Matrix.sub_mul,difference,sub_nonneg] at n

theorem below (a : effect A) : A*A ≤ A := by
  have n := ((Commute.one_right A).sub_right (Commute.refl A)).mul_nonneg a.1
    (sub_nonneg.mpr a.2)
  rwa [Matrix.mul_sub,Matrix.mul_one,sub_nonneg] at n

theorem root_self (a : 0 ≤ A) : CFC.sqrt A * CFC.sqrt A=A :=
  CFC.sqrt_mul_sqrt_self _ a

theorem root_herm (A : Operator I) : (CFC.sqrt A).IsHermitian :=
  IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)

theorem root_effect (a : effect A) : effect (CFC.sqrt A) := by
  refine ⟨CFC.sqrt_nonneg _,(CStarAlgebra.norm_le_one_iff_of_nonneg _ (CFC.sqrt_nonneg _)).mp ?_⟩
  have n : ‖(CFC.sqrt A)ᴴ*CFC.sqrt A‖=‖CFC.sqrt A‖*‖CFC.sqrt A‖ :=
    CStarRing.norm_star_mul_self
  rw [(root_herm A).eq,root_self a.1] at n
  nlinarith [(CStarAlgebra.norm_le_one_iff_of_nonneg _ a.1).mpr a.2]

theorem root_bound (a : effect A) : A ≤ CFC.sqrt A := by
  simpa only [root_self a.1] using below (root_effect a)

theorem factor (a : 0 ≤ A) : CFC.sqrt A * (CFC.sqrt A)ᴴ=A := by
  rw [(root_herm A).eq,root_self a]

theorem positive_dot (r : 0 ≤ R) (a : 0 ≤ A) : 0 ≤ dot R A := by
  rw [← factor r,evaluate]
  exact sandwich a _

theorem dot_mono (r : 0 ≤ R) (a : A ≤ B) : dot R A ≤ dot R B := by
  rw [← factor r,evaluate,evaluate]
  exact monotone_pair a _

theorem dot_max (R : Operator I) : dot R 1=mass R := by rw [dot,Matrix.mul_one,mass]

theorem mass_bound (r : 0 ≤ R) (a : effect A) : dot R A ≤ mass R :=
  (dot_mono r a.2).trans_eq (dot_max R)

end ClockFlow.Recall
