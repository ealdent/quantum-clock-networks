import ClockFlow.AnswerTurn

/-! An explicit bit with an idle and an active command. Their joint
contrasts need no succession to define and exclude every fixed table. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

theorem aligned (u : Symmetry U) (e : U*reflect F= -(reflect F*U)) :
    oddPart U F=reflect F := by
  have m := congrArg (fun X => X*U) e
  dsimp only at m
  rw [neg_mul,Matrix.mul_assoc (reflect F),u.sq,Matrix.mul_one,
    reflect,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,
    Matrix.smul_mul,u.sq] at m
  have t : U*F*U=1-F := by
    apply (smul_right_injective (Operator I) (two_ne_zero (α:=ℝ)))
    dsimp only
    rw [smul_sub,two_smul ℝ (1:Operator I)]
    rw [sub_eq_iff_eq_add.mp m]
    abel
  rw [oddPart,t,reflect,two_smul]
  abel

theorem no_list [Nonempty I] (p : IsStarProjection P) (w : Symmetry W)
    (e : reflect P * W= -(W * reflect P)) (g : parent G) (a b : L → Bool) :
    ¬oneState P (pull (singleOp (turn (reflect P) W)) P) (read G a) (read G b) := by
  intro h
  let F := pull (singleOp (turn (reflect P) W)) P
  have f : F ∈ Set.Icc 0 1 :=
    pull_effect (single_complete (turn_symm (mirror p) w e).unit) ⟨p.nonneg,p.le_one⟩
  have n := recorded p f g h
  have z := (mirror p).compatible.mpr (reflect_commutes.mpr n)
  have d : reflect F=W := turn_result p w e
  rw [aligned (mirror p) (by rw [d]; exact e),d] at z
  have s := w.score
  rw [z] at s
  simp [dot] at s
  exact (show (Fintype.card I:ℝ)≠0 by positivity) s.symm

def zBit := Snapshot.readout false
def xBit := Conserving.swap false true

theorem z_bit : IsStarProjection zBit :=
  ⟨Snapshot.readout_square _,Snapshot.readout_adj _⟩

theorem x_bit : Symmetry xBit := by
  have h : xBitᴴ=xBit := swap_adj _ _
  exact ⟨h,by simpa only [xBit,swap_adj] using before (swap_unit false true)⟩

theorem bit_anti : reflect zBit * xBit= -(xBit * reflect zBit) := by
  rw [reflect,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one]
  ext i j : 1
  cases i <;> cases j <;> norm_num [zBit,xBit,Snapshot.readout,swap,Complex.real_smul]

theorem bit_no_list {T : L → Operator Bool} (g : parent T) (a b : L → Bool) :
    ¬oneState zBit (pull (singleOp (turn (reflect zBit) xBit)) zBit) (read T a) (read T b) :=
  no_list z_bit x_bit bit_anti g a b

end ClockFlow.Answer
