import ClockFlow.CommandInsert

/-! A single notebook question with a nonzero probability on the balanced clock pair. -/
noncomputable section
namespace ClockFlow.Commands
open Matrix Finset Conserving
open Order (archive archive_density)
open Tag (ket state complete balance)
open Partition (Sharp)
open Unseen (forget scalarQuiet small)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {F : G → L → Operator I} {C : G → L → Operator J}
  {Y : Operator (I × J)} {P : G → L → Operator (I × J)}

open Shifts

theorem click_half (r : GroundRelation.density R) (u : U ∈ unitary (Operator I))
    (x : trace (U*R)=0) : Repeat.click 1 U R=1/2 := by
  have y := congrArg star x
  rw [← trace_conjTranspose,conjTranspose_mul,r.1.isHermitian.eq,star_zero] at y
  have t : trace (U*R*Uᴴ)=1 := by rw [trace_mul_cycle,before u,Matrix.one_mul,r.2]
  rw [Repeat.click,Repeat.dark,channel,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,trace_smul,trace_smul,expand,t,conjTranspose_one,Matrix.mul_one,x,
    Matrix.one_mul,y,Matrix.mul_one,r.2]
  norm_num

theorem eighth :
    chance (Twin.proposed question first true) (Twin.proposed question first false) mixture=1/8 := by
  rw [inserted mix_density.1.nonneg,click_half mix_density first_allowed.1 balanced_overlap]
  norm_num

theorem excluded (J : Type*) [Fintype J] [DecidableEq J] :
    ¬asRecords J (Twin.proposed question first) mixture := by
  intro z
  have x := (needed mix_density z).2 true false
  have e := (zero mix_density.1.nonneg).mpr x
  rw [eighth] at e
  norm_num at e

theorem full_excluded (J : Type*) [Fintype J] [DecidableEq J] :
    ¬asFull J (Twin.proposed question first) mixture :=
  fun h => excluded _ (fewer h)

end ClockFlow.Commands
