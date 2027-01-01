import ClockFlow.StaticScore
import ClockFlow.MirrorClocks

/-! Compactness of the density matrices, including singular states. Use a continuous image of normalized amplitude matrices. -/
noncomputable section
namespace ClockFlow.StaticTest
open Finset Module Matrix Conserving
open GroundRelation (density)
open Tag (weight)
open Answer (dot)
open scoped ComplexOrder MatrixOrder
variable {T I G : Type*} [Fintype I] [DecidableEq I] {X Y R U A B : Operator I}
  {H : G → Operator I} {W : Set (Operator I)} {F : T → Operator I} {p δ : T → ℝ}

section
open scoped Matrix.Norms.Elementwise

theorem bounded_factor {I : Type*} [Fintype I] {X : Matrix I I ℂ} (h : weight X=1) : ‖X‖≤1 := by
  rw [Tag.weight_sum] at h
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  have b : Complex.normSq (X i j)≤1 := by
    rw [← h]
    exact (single_le_sum (f:=fun k => Complex.normSq (X i k))
      (fun _ _ => Complex.normSq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f:=fun a => ∑ k, Complex.normSq (X a k))
        (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) (mem_univ i))
  rw [Complex.normSq_eq_norm_sq] at b
  nlinarith

theorem compact_unit (I : Type*) [Fintype I] : IsCompact {X : Matrix I I ℂ | weight X=1} := by
  have v : Continuous (fun X : Matrix I I ℂ => weight X) :=
    Complex.continuous_re.comp
      (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_trace
  have c := isClosed_eq v (continuous_const (y:=(1:ℝ)))
  letI := FiniteDimensional.proper_real (Matrix I I ℂ)
  exact (isCompact_closedBall (0:Matrix I I ℂ) 1).of_isClosed_subset c fun X h => by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact bounded_factor h

end
open scoped Matrix.Norms.L2Operator

theorem factors (I : Type*) [Fintype I] [DecidableEq I] :
    {R : Operator I | density R}=(fun M => M*Mᴴ) '' {M : Operator I | weight M=1} := by
  ext R
  constructor
  · intro h
    change density R at h
    exact ⟨CFC.sqrt R,MirrorRegion.normalized h,Repeat.root_gram h.1.nonneg⟩
  rintro ⟨M,h,rfl⟩
  refine ⟨posSemidef_self_mul_conjTranspose M,?_⟩
  rw [trace_mul_comm,← Tag.weight_cast,show weight M=1 from h,Complex.ofReal_one]

theorem compact (I : Type*) [Fintype I] [DecidableEq I] : IsCompact {R : Operator I | density R} := by
  rw [factors]
  exact (compact_unit I).image (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)

end ClockFlow.StaticTest
