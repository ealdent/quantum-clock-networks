import ClockFlow.CoherenceZero

/-! Extract the idle component by a linear compression. This is an
identity on matrices and requires no extra physical operation. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

omit [DecidableEq I] in
theorem restriction {Y : Operator (I × L)} (p : P.IsHermitian)
    (c : Commute (blockDiagonal (fun _ : L => P)) Y)
    (f : ∀ i, Commute P (F i)) : Commute P ((stack F)ᴴ*Y*stack F) := by
  let B := blockDiagonal (fun _ : L => P)
  have g : B*stack F=stack F*P := by
    rw [show B=blockDiagonal (fun _ : L => P) from rfl,blocks,stack_product]
    exact congrArg stack (funext fun i => (f i).eq)
  have b := Order.reverse p (charge_herm fun _ => p) g
  change B*Y=Y*B at c
  rw [Commute,SemiconjBy,← Matrix.mul_assoc,← Matrix.mul_assoc,← b,
    Matrix.mul_assoc _ B Y,c]
  simp only [Matrix.mul_assoc,g]

def extract (F : L → Operator I) (l : Bool × L) := if l.1 then 0 else F l.2

omit [DecidableEq L] in
theorem side (K : L → Operator I) (f : Tag.complete F) :
    (stack (extract F))ᴴ*stack (superpose K F)=Tag.factor Bool • (1:Operator I) := by
  rw [stack_pair,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [extract,superpose,Bool.false_eq_true,if_true,if_false,conjTranspose_zero,
    Matrix.zero_mul,smul_zero,sum_const_zero,zero_add,Matrix.mul_smul]
  rw [← smul_sum,show ∑ i, (F i)ᴴ*F i=1 from f]

omit [DecidableEq L] in
theorem idle_part (K : L → Operator I) (f : Tag.complete F) (R : Operator I) :
    (stack (extract F))ᴴ*archive (superpose K F) R*stack (extract F)=(1/2:ℝ) • R := by
  have h := congrArg Matrix.conjTranspose (side K f)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_smul,conjTranspose_one] at h
  rw [archive,← Matrix.mul_assoc,← Matrix.mul_assoc,side K f,Matrix.mul_assoc _ _ (stack _),
    h,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,smul_smul,half_scalar]

theorem recover (p : IsStarProjection P) (c : Commute (system P) (archive (actual P U) R)) :
    Commute P R := by
  let F := Twin.proposed P U false
  have x : ∀ l, Commute P (extract F l) := by
    rintro ⟨v,l⟩
    cases v
    · change Commute P (bit P l.2 * 1 * bit P l.1)
      exact (((Twin.quiet_bit (Commute.refl P) l.2).symm.mul_right
        (Commute.one_right _))).mul_right (Twin.quiet_bit (Commute.refl P) l.1).symm
    exact Commute.zero_right _
  have a : Tag.complete F := record_ok p (unitary _).one_mem
  have z := restriction p.isSelfAdjoint c x
  rw [actual,combined,idle_part _ a,Commute,SemiconjBy,Matrix.mul_smul,Matrix.smul_mul] at z
  exact (smul_right_inj (by norm_num : (1/2:ℝ)≠0)).mp z

end ClockFlow.Coherence
