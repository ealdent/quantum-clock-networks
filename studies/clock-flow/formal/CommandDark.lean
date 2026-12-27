import ClockFlow.CommandScore

/-! Uniform recombination of answers and opposite signs on two commands. -/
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

omit [DecidableEq L] in
theorem single_dark (x : Bool × L) :
    star (dark L x)*Tag.factor Bool=(Tag.factor L*(1/2))*sign x.1 := by
  have t : star (sign x.1)=sign x.1 := by cases x.1 <;> simp [sign]
  rw [dark,StarMul.star_mul,StarMul.star_mul,star_star,t,mul_assoc,half]
  ring

omit [DecidableEq L] in
theorem norm_dark [Nonempty L] : (∑ i, star (dark L i)*dark L i)=1 := by
  have h (i : Bool × L) :
      star (dark L i)*dark L i=(1/2)*(Fintype.card L:ℂ)⁻¹ := by
    have t : sign i.1 * sign i.1=1 := by cases i.1 <;> simp [sign]
    calc
      _ = (star (dark L i)*Tag.factor Bool)*(star (Tag.factor L)*sign i.1) := by
        rw [mul_assoc]; rfl
      _ = (1/2)*(star (Tag.factor L)*Tag.factor L)*(sign i.1*sign i.1) := by
        rw [single_dark]; ring
      _ = _ := by rw [t,scale,mul_one]
  simp_rw [h]
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul]
  have z : (Fintype.card L:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp

omit [DecidableEq I] [DecidableEq L] [Fintype I] in
theorem collapse (K T : L → Operator I) :
    amplitude (dark L) (superpose K T)=Tag.factor L • Repeat.arms (total T) false (total K) := by
  simp only [amplitude,superpose,smul_smul,single_dark,Fintype.sum_prod_type,Fintype.sum_bool,
    Bool.false_eq_true,if_true,if_false,sign,mul_one,mul_neg_one,neg_smul,← Finset.smul_sum,
    sum_neg_distrib,Repeat.dark,total,smul_sub]
  simp only [sub_eq_add_neg]

end ClockFlow.Commands
