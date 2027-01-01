import ClockFlow.PhaseDiskDecision

/-! The relative shift and the compensating exchange anticommute on the occupied sector alone. -/
noncomputable section
namespace ClockFlow.PhaseDisk
open Matrix Finset Conserving
open Order (archive)
open Tag (complete weight)
open Answer (dot dot_symm dot_scale dot_sum Symmetry)
open Recall (mass dot_max add_score scale_score)
open PhaseLaw (mixture reject)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D G : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Fintype D] [Fintype G] {R A B X Y U V : Operator I}
  {K T : L → Operator I} {z : ℂ} {W : D → Operator I} {a : D → ℂ}
  {F : G → Operator I} {Z : G → D → ℂ}

open Shifts
open PhaseLaw (commands swapLevels steady Pair)

theorem hermitian (b : Bool) : (commands b).IsHermitian := by
  cases b
  · exact swap_adj _ _
  change firstᴴ=first
  rw [first,diagonal_conjTranspose]
  apply congrArg diagonal
  funext ⟨a,b⟩
  cases a <;> norm_num [left,Shifts.phase,Shifts.level,Complex.exp_pi_mul_I]

theorem symm (b : Bool) : Symmetry (commands b) := by
  have x := before (PhaseLaw.allowed b).1
  rw [(hermitian b).eq] at x
  exact ⟨hermitian b,x⟩

theorem opposite : (first*swapLevels + swapLevels*first)*Shifts.mixture=0 := by
  have a : first*input=input := by
    simpa [SourceSign.seed,SourceSign.sign] using SourceSign.phase true
  have b : first*upper= -upper := by
    simpa [SourceSign.seed,SourceSign.sign] using SourceSign.phase false
  have t : swapLevels*input=Matrix.single (true,true) (false,false) 1 := exchange_ray _ _
  have u : swapLevels*upper=Matrix.single (false,false) (true,true) 1 := by
    rw [swapLevels,swap_reverse]
    exact exchange_ray _ _
  rw [Shifts.mixture,Matrix.mul_smul,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,
    Matrix.mul_assoc,Matrix.mul_assoc swapLevels,Matrix.mul_assoc first,Matrix.mul_assoc swapLevels,
    a,b,Matrix.mul_neg,t,u,first,diag_single,diag_single]
  norm_num [left,Shifts.phase,Shifts.level,Complex.exp_pi_mul_I]

theorem clocks : directions commands Shifts.mixture := by
  refine ⟨symm,?_⟩
  rintro (_|_) (_|_) n
  · exact (n rfl).elim
  · rw [add_comm]
    exact opposite
  · exact opposite
  exact (n rfl).elim

omit [DecidableEq L] in
theorem disk {B C : Bool → L → Operator Pair}
    (b : ∀ i, complete (B i)) (c : ∀ i, complete (C i)) (e : Bool → ℝ) :
    fit commands B C Shifts.mixture e ↔ (1-2*e true)^2+(1-2*e false)^2≤1 := by
  rw [exact clocks mix_density steady b c,size,Fintype.sum_bool]
  rfl

end ClockFlow.PhaseDisk
