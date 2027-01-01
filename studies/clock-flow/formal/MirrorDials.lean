import ClockFlow.MirrorCoordinates

/-! The two product orders can have independent rejection rates. Two phases on the same qubit suffice. -/
noncomputable section
namespace ClockFlow.MirrorRegion
open Matrix Finset Conserving
open Order (archive)
open Tag (weight complete balance ket)
open Recall (pairing symmetric diagonal_pair scaled difference sub_value sum_value)
open MirrorOrder (here error rival)
open Separated (remote)
open Unseen (forget)
open scoped ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {K T : L → Operator I}
  {S : Operator (I × J)} {U V R A B X Y M N P : Operator I} {C E : Operator J}
  {p q r a b c : ℝ}

def radius (p : ℝ) := Real.sqrt (1-p^2)

theorem radius_sq (h : p^2≤1) : radius p^2=1-p^2 := Real.sq_sqrt (sub_nonneg.mpr h)

theorem choose_phase (h : region p q r) :
    ∃ z : ℂ, conj z*z=1 ∧ r= -(p*q+radius p*radius q*z.re) := by
  let v := radius p*radius q
  have i : (r+p*q)^2≤v^2 := by
    unfold v
    rw [mul_pow,radius_sq h.1,radius_sq h.2.1]
    exact h.2.2
  have j : ∃ x : ℝ, x^2≤1 ∧ v*x= -(r+p*q) := by
    by_cases e : v=0
    · rw [e,zero_pow (by decide : 2≠0)] at i
      have m := sq_eq_zero_iff.mp (le_antisymm i (sq_nonneg _))
      exact ⟨0,by norm_num,by rw [m,mul_zero,neg_zero]⟩
    refine ⟨-(r+p*q)/v,?_,mul_div_cancel₀ _ e⟩
    rw [div_pow,neg_sq,div_le_iff₀ (sq_pos_of_ne_zero e),one_mul]
    exact i
  obtain ⟨x,w,y⟩ := j
  refine ⟨⟨x,radius x⟩,?_,?_⟩
  · rw [← Complex.normSq_eq_conj_mul_self]
    have g : Complex.normSq ⟨x,radius x⟩=1 := by
      rw [Complex.normSq_apply]
      nlinarith [radius_sq w]
    rw [g,Complex.ofReal_one]
  change r= -(p*q+v*x)
  rw [y]
  ring

def dial (z : ℂ) : Operator Bool :=
  diagonal fun i => if i then z else 1

theorem dial_valid {z : ℂ} (e : conj z*z=1) : dial z ∈ unitary (Operator Bool) := by
  apply unitary.mem_iff.mpr
  change (dial z)ᴴ*dial z=1 ∧ dial z*(dial z)ᴴ=1
  rw [dial,diagonal_conjTranspose,diagonal_mul_diagonal,diagonal_mul_diagonal]
  constructor <;> ext i j : 1 <;> cases i <;> cases j <;>
    simp [e,mul_comm z (conj z)]

end ClockFlow.MirrorRegion
