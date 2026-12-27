import ClockFlow.CommandDark

/-! One sharp yes/no test of the command and the notebook alone. Every common sharp account has zero rate. -/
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

open Coherence (superpose)
open Answer (dot)

def chance (K T : L → Operator I) (R : Operator I) :=
  dot (archive (superpose K T) R) (test I (dark L))

omit [DecidableEq L] in
theorem score (r : 0≤R) (K T : L → Operator I) :
    chance K T R=(Fintype.card L:ℝ)⁻¹ * Repeat.click (total T) (total K) R := by
  rw [chance,acceptance,collapse]
  have t : ∀ (U M : Operator I),
      (trace (channel U (M*Mᴴ))).re=Tag.weight (U*M) := by
    intro U M
    rw [channel,Tag.weight,trace_mul_comm (U*M)ᴴ,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [← Repeat.root_gram r,t,Repeat.click_mass,Matrix.smul_mul,Tag.weight_scale,Tag.factor_square]

omit [DecidableEq L] in
theorem zero [Nonempty L] (r : 0≤R) :
    chance K T R=0 ↔ total K*R=total T*R := by
  rw [score r,mul_eq_zero,or_iff_right (by positivity),Repeat.dark_when_equal r]

omit [DecidableEq L] in
theorem positive [Nonempty L] (r : 0≤R) :
    0<chance K T R ↔ total K*R≠total T*R := by
  have h : 0≤chance K T R := by
    rw [score r]
    exact mul_nonneg (by positivity) (Repeat.dark_chance r _ _)
  rw [lt_iff_le_and_ne,and_iff_right h,ne_comm,ne_eq,zero r]

omit [DecidableEq L] in
theorem silent (k : Sharp K) (t : Sharp T) (R : Operator I) :
    chance K T R=0 := by
  rw [chance,acceptance,collapse,show total T=1 from t.full,show total K=1 from k.full,
    Repeat.dark,sub_self]
  simp [channel]

end ClockFlow.Commands
