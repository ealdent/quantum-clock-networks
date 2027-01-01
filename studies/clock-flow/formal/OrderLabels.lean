import ClockFlow.OrderProbe

/-! Bundle all the reference probes into one measurement with
label (choice pair, output). No changing basis or preparing a new state. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D S T A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {K : S → T → A → B → Operator I}
  {C : S → T → A → D → B → Operator I} {E : D → Operator I}
  {p : B} {q : A}
open Answer
variable {X Y R H : Operator I}
variable [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]

abbrev Ref (S T A : Type*) := (S × T) × A

def refScale (S T : Type*) [Fintype S] [Fintype T] : ℝ :=
  (Fintype.card (S × T):ℝ)⁻¹

def label (K : S → T → A → B → Operator I) (j : Ref S T A) :=
  refScale S T • gram (K j.1.1 j.1.2 j.2)

theorem scale_pos (S T : Type*) [Fintype S] [Fintype T] [Nonempty S] [Nonempty T] :
    0 < refScale S T := by unfold refScale; positivity

omit [DecidableEq A] [DecidableEq B] in
theorem label_parent (k : full K) : parent (fun j => (label K j)ᵀ) := by
  constructor
  · intro j
    apply transpose_pos
    rw [nonneg_iff_posSemidef]
    exact (nonneg_iff_posSemidef.mp (gram_pos _)).smul (scale_pos S T).le
  rw [← Matrix.transpose_sum,Fintype.sum_prod_type]
  simp only [label,← smul_sum]
  have r (x : S × T) : (∑ a, gram (K x.1 x.2 a))=1 := (marginal k _ _).2
  simp_rw [r]
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,refScale,
    inv_mul_cancel₀ (by positivity),one_smul,transpose_one]

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Nonempty S] [Nonempty T] in
theorem label_conserves (h : ∀ i, (E i).IsHermitian)
    (c : ∀ s t a i b, (C s t a i b).IsHermitian)
    (e : ∀ s t a, preserves E (C s t a) (K s t a))
    (i : D) (s : S) (t : T) (a : A) (j : Ref S T A) :
    Commute (balance (E i) (E i)) ((gram (K s t a)) ⊗ₖ (label K j)ᵀ) := by
  apply preserve_charge ((e s t a).total h (c s t a) i).symm
  exact (((e _ _ _).total h (c _ _ _) i).symm.smul_right _)

end ClockFlow.Order
