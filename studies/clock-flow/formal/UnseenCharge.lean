import ClockFlow.UnseenSource

/-! If the coefficient matrices intertwine Hermitian charges then the
same sharp device conserves them and the source lies in their common
zero sector, even for noncommuting charges. -/
noncomputable section
namespace ClockFlow.Unseen
open Matrix Finset Conserving
open Order (archive archive_block archive_density charge_herm)
open Tag (ket state balance balance_herm zero_sector complete)
open Partition (Sharp Pieces fill quiet)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R U A : Operator I} {B : Operator J} {X : Operator (I × L)}
  {S Z : Operator (I × J)} {K : L → Operator I} {C : L → Operator (I × J)}
  {M : L → Matrix I J ℂ} {V W : Matrix I J ℂ}

omit [DecidableEq I] [DecidableEq J] [Fintype L] [DecidableEq L] in
theorem null_atom {i : L} (z : Z*ket (M i)=0) : Z*atom M i=0 := by
  rw [atom,fit,← Matrix.mul_assoc,← Matrix.mul_assoc,z,Matrix.zero_mul,Matrix.zero_mul]

omit [DecidableEq I] [DecidableEq J] [Fintype L] [DecidableEq L] in
theorem atom_stays (k : Z.IsHermitian) (z : ∀ i, Z*ket (M i)=0) (i : L) :
    Commute Z (atom M i) := by
  have a := null_atom (z i)
  have b := congrArg Matrix.conjTranspose a
  have h : (atom M i)ᴴ=atom M i := fit_adjoint rfl
  rw [conjTranspose_mul,h,k.eq,conjTranspose_zero] at b
  exact a.trans b.symm

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem null_source (z : ∀ i, Z*ket (M i)=0) : Z*source M=0 := by
  have h : Z*ket (∑ i, M i)=0 := by
    rw [ket_sum,Matrix.mul_sum]
    exact sum_eq_zero fun i _ => z i
  rw [source,state,← Matrix.mul_assoc,h,Matrix.zero_mul]

theorem conserve (a : A.IsHermitian) (b : B.IsHermitian) (z : ∀ i, A*M i=M i*B) (p : L) :
    balance A B*source M=0 ∧ ∀ i, Commute (balance A B) (device M p i) := by
  have g (i : L) := zero_sector (z i)
  exact ⟨null_source g,Partition.fill_stays (atom_stays (balance_herm a b) g) p⟩

end ClockFlow.Unseen
