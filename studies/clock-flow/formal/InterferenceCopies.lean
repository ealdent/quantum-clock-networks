import ClockFlow.InterferenceCoin

/-! Product states with possibly different factors at each site. A random choice at each site averages separately. -/
noncomputable section
namespace ClockFlow.Interference
open Matrix Finset Conserving
open Order (archive)
open Tag (ket state weight complete)
open Partition (Sharp)
open Commands (total records)
open Repeat (bit)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
  {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {C E : L → Operator J}
  {P Q : Operator L}

def joint (n : ℕ) (X : Fin n → Operator I) : Operator (Fin n → I) :=
  Matrix.of fun a b => ∏ i, X i (a i) (b i)

omit [DecidableEq I] in
theorem joint_product (n : ℕ) (X Y : Fin n → Operator I) :
    joint n X * (joint n Y)ᴴ=joint n (fun i => X i*(Y i)ᴴ) := by
  ext a b : 1
  simp only [joint,Matrix.mul_apply,conjTranspose_apply,of_apply]
  have t := Fintype.prod_sum (κ:=fun _ : Fin n => I)
    (fun i x => X i (a i) x * star (Y i (b i) x))
  simp only [prod_mul_distrib,← star_prod] at t
  exact t.symm

omit [DecidableEq I] in
theorem joint_trace (n : ℕ) (X : Fin n → Operator I) :
    trace (joint n X)=∏ i, trace (X i) := by
  exact (Fintype.prod_sum (κ:=fun _ : Fin n => I) (fun i x => X i x x)).symm

theorem joint_ok {n : ℕ} {X : Fin n → Operator I} (r : ∀ i, GroundRelation.density (X i)) :
    GroundRelation.density (joint n X) := by
  constructor
  · have e : joint n (fun i => CFC.sqrt (X i))* (joint n (fun i => CFC.sqrt (X i)))ᴴ=
        joint n X := by
      rw [joint_product]
      exact congrArg (joint n) (funext fun i => Repeat.root_gram (r i).1.nonneg)
    rw [← e]
    exact posSemidef_self_mul_conjTranspose _
  rw [joint_trace]
  exact prod_eq_one fun i _ => (r i).2

omit [DecidableEq I] [Fintype I] in
theorem fresh (n : ℕ) (X : Bool → Operator I) :
    joint n (fun _ => Coherence.blend (1/2) (X true) (X false))=
    ((1/2:ℂ)^n) • ∑ s : Fin n → Bool, joint n (fun i => X (s i)) := by
  ext a b : 1
  have h (i : Fin n) : Coherence.blend (1/2) (X true) (X false) (a i) (b i)=
      ∑ t : Bool, (1/2:ℂ) * X t (a i) (b i) := by
    rw [Coherence.blend,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Fintype.sum_bool,
      Complex.real_smul,Complex.real_smul]
    push_cast
    ring
  simp only [joint,of_apply,Matrix.smul_apply,Matrix.sum_apply,h,smul_eq_mul]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_sum]

end ClockFlow.Interference
