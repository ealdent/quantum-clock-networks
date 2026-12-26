import ClockFlow.TagMenu

/-! The command and system start in a product state. Measuring the
command jointly with one effect recovers the full joint law. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}
open scoped MatrixOrder
variable {C₀ : Type*} [Fintype C₀] [DecidableEq C₀] [DecidableEq I]
  {F₀ D : C₀ → Operator I} {p : C₀ → ℝ}

def independent (R : Operator I) (p : C₀ → ℝ) :=
  blockDiagonal fun c => (p c:ℂ) • R

omit [Fintype I] [DecidableEq I] [Fintype C₀] in
theorem factorizes (R : Operator I) (p : C₀ → ℝ) :
    independent R p=R ⊗ₖ diagonal (fun c => (p c:ℂ)) := by
  ext ⟨i,c⟩ ⟨j,d⟩ : 1
  by_cases h : c=d
  · subst d
    simp [independent,kroneckerMap_apply,mul_comm]
  simp [independent,h,kroneckerMap_apply,blockDiagonal_apply]

theorem product_density (d : GroundRelation.density X) (n : ∀ c, 0 ≤ p c)
    (s : ∑ c, p c=1) : GroundRelation.density (independent X p) := by
  constructor
  · rw [← nonneg_iff_posSemidef]
    apply menu_nonneg
    intro c
    rw [nonneg_iff_posSemidef]
    exact d.1.smul (show (0:ℂ) ≤ (p c:ℂ) from Complex.nonneg_iff.mpr ⟨n c,rfl⟩)
  rw [independent,trace_blockDiagonal]
  simp only [trace_smul,d.2,smul_eq_mul,mul_one,← Complex.ofReal_sum,s,Complex.ofReal_one]

omit [DecidableEq I] in
theorem product_stationary (h : Commute A X) (p : C₀ → ℝ) :
    Commute (blockDiagonal (fun _ : C₀ => A)) (independent X p) := by
  apply menu_commute
  intro c
  rw [Commute,SemiconjBy,Matrix.mul_smul,Matrix.smul_mul,h.eq]

theorem joint_read (R : Operator I) (F₀ : C₀ → Operator I) (p : C₀ → ℝ) (c : C₀) :
    (trace (independent R p * (flag I c * blockDiagonal F₀))).re =
      p c * (trace (R*F₀ c)).re := by
  rw [independent,flag,← blockDiagonal_mul,← blockDiagonal_mul,trace_blockDiagonal,
    sum_eq_single c]
  · simp
  · intro d _ h
    simp [h]
  exact fun t => (t (mem_univ c)).elim

theorem command_weight (d : GroundRelation.density X) (p : C₀ → ℝ) (c : C₀) :
    (trace (independent X p * flag I c)).re=p c := by
  simpa only [blockDiagonal_one,Pi.one_apply,Matrix.mul_one,d.2,Complex.one_re,mul_one] using
    joint_read X 1 p c

end ClockFlow.Tag
