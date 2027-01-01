import ClockFlow.PhaseLawDecision

/-! The zero-rate condition is also sufficient, including when comparing distinct settings coherently. -/
noncomputable section
namespace ClockFlow.PhaseLaw
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight)
open Coherence (superpose rangeTest)
open Answer (dot)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U V X : Operator I} {K T : L → Operator I} {z : ℂ}

omit [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem joint (K T : L → Operator I) (q : U*R=z • R)
    (i : Bool × L) : through K T U i*R=scalar K T z i*R := by
  rcases i with ⟨a,i⟩
  cases a
  · rfl
  change (Tag.factor Bool • (K i*U))*R=(Tag.factor Bool • z • K i)*R
  rw [Matrix.smul_mul,Matrix.mul_assoc,q,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem on_support (r : R.IsHermitian) (q : U*R=z • R) (K T : L → Operator I) :
    archive (through K T U) R=archive (scalar K T z) R :=
  SourceSign.archive_of_columns r (joint K T q)

variable [Fintype D] {W : D → Operator I} {a : D → ℂ}

omit [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem combination (K T : L → Operator I) (w : ∀ d, 0≤W d) (b : ∑ d, W d=R)
    (h : ∀ d, U*W d=a d • W d) :
    mixture K T a W=archive (through K T U) R := by
  rw [← b]
  calc
    _ = ∑ d, archive (through K T U) (W d) :=
      sum_congr rfl fun d _ => (on_support
        (nonneg_iff_posSemidef.mp (w d)).isHermitian (h d) K T).symm
    _ = _ := by rw [archive,Matrix.mul_sum,Matrix.sum_mul]; rfl

omit [DecidableEq L] in
theorem criterion (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I))
    (w : ∀ d, 0≤W d) (b : ∑ d, W d=R) :
    mixture K T a W=archive (through K T U) R ↔ ∀ d, U*W d=a d • W d := by
  refine ⟨fun e => (no_click k t u w a).mp ?_,combination K T w b⟩
  have r : 0≤R := by rw [← b]; exact sum_nonneg fun i _ => w i
  rw [e,zero k t u r]

end ClockFlow.PhaseLaw
