import ClockFlow.CoherenceWitness

/-! The two records and the command have neutral charges. The archive
and its distinguishing effect respect every inherited conservation law. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

omit [DecidableEq I] in
theorem archive_commutes (a : A.IsHermitian) (k : ∀ i, Commute A (K i)) (r : Commute A R) :
    Commute (blockDiagonal (fun _ : L => A)) (archive K R) :=
  archive_preserves (E:=fun _ : Unit => A) (C:=fun _ _ => A) (fun _ => a)
    (fun _ _ => a) (fun _ i => (k i).eq) () r

omit [DecidableEq I] in
theorem archive_kernel (k : ∀ i, Commute A (K i)) (z : A*R=0) :
    blockDiagonal (fun _ : L => A) * archive K R=0 := by
  have t : blockDiagonal (fun _ : L => A) * stack K=stack K*A := by
    rw [blocks,stack_product]
    exact congrArg stack (funext fun i => (k i).eq)
  rw [archive,← Matrix.mul_assoc,← Matrix.mul_assoc,t,Matrix.mul_assoc _ A R,z,
    Matrix.mul_zero,Matrix.zero_mul]

theorem range_commutes (a : A.IsHermitian) (k : ∀ i, Commute A (K i)) :
    Commute (blockDiagonal (fun _ : L => A)) (rangeTest K) := by
  simpa only [archive,Matrix.mul_one] using archive_commutes a k (Commute.one_right A)

theorem stationary (a : ∀ i, (H i).IsHermitian) (x : P ∈ symmetries H)
    (z : allowed H U) (i : D) (r : Commute (H i) R) :
    Commute (system (H i)) (archive (actual P U) R) ∧
    Commute (system (H i)) (witness P U) := by
  have k : ∀ l, Commute (H i) (actual P U l) :=
    fun l => (central_iff.mp (actual_here x z l) _ ⟨i,Or.inl rfl⟩).symm
  have c : Commute (system P) (system (H i)) :=
    Tag.menu_commute fun _ => central_iff.mp x _ ⟨i,Or.inl rfl⟩
  exact ⟨archive_commutes (a i) k r,
    test_commutes (Answer.reflect_commutes.mpr c).symm (range_commutes (a i) k)⟩

theorem stays_zero (x : P ∈ symmetries H) (z : allowed H U) (i : D) (r : H i*R=0) :
    system (H i) * archive (actual P U) R=0 :=
  archive_kernel (fun l => (central_iff.mp (actual_here x z l) _ ⟨i,Or.inl rfl⟩).symm) r

end ClockFlow.Coherence
