import ClockFlow.SeparatedDecision

/-! Keep all coherences across the two setting choices as well as the
answers. One and the same distributed source reproduces every block for a
fixed inserted operation. -/
noncomputable section
namespace ClockFlow.Separated
open Matrix Finset Conserving
open Order (archive archive_block archive_density)
open Tag (ket state balance zero_sector complete)
open Partition (Sharp quiet)
open Unseen (matchesAll common)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
  {R U A B : Operator I} {S : Operator (I × J)}
  {P : L → Operator I} {Q : D → Operator I} {C : L → Operator J}
  {M : Matrix I J ℂ}

omit [DecidableEq I] [DecidableEq J] in
theorem between (T F : Operator (I × J)) (M N V : Matrix I J ℂ)
    (t : T*ket V=ket M) (f : F*ket V=ket N) :
    Unseen.forget (T*state V*Fᴴ)=M*Nᴴ := by
  rw [state,← Matrix.mul_assoc,t,Matrix.mul_assoc,← conjTranspose_mul,f,Unseen.reduce_pair]

omit [DecidableEq L] [Fintype L] [DecidableEq D] [Fintype D] in
theorem cross (r : GroundRelation.density R) (u : Operator I)
    {F : L → Operator I} (p : quiet P R) (f : quiet F R)
    (Q T : D → Operator I) (x y : L × D) :
    Unseen.forget (localPair P Q x*prepared u R*(localPair F T y)ᴴ)=
      chain P u Q x*R*(chain F u T y)ᴴ := by
  rw [prepared,between _ _ _ _ _ (prepared_move r p u Q x) (prepared_move r f u T y),
    Unseen.small,Unseen.small,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc (chain P u Q x),Repeat.root_gram r.1.nonneg]

omit [DecidableEq L] [Fintype L] [DecidableEq D] [Fintype D] in
theorem family {G E : Type*} (r : GroundRelation.density R) (u : Operator I)
    (F : G → L → Operator I) (f : ∀ s, quiet (F s) R) (T : E → D → Operator I)
    (s v : G) (t w : E) (x y : L × D) :
    Unseen.forget (localPair (F s) (T t) x*prepared u R*(localPair (F v) (T w) y)ᴴ)=
      chain (F s) u (T t) x*R*(chain (F v) u (T w) y)ᴴ :=
  cross r u (f s) (f v) (T t) (T w) x y

omit [DecidableEq L] [DecidableEq D] in
theorem split_account (r : GroundRelation.density R)
    (p : Sharp P) (u : U ∈ unitary (Operator I)) (q : Sharp Q) (c : quiet P R) :
    GroundRelation.density (prepared U R) ∧ Sharp (localPair P Q) ∧
    matchesAll (localPair P Q) (prepared U R) (archive (chain P U Q) R) ∧
    ∀ A : Operator I, Commute A R → Commute A U → (∀ i, Commute A (P i)) →
      (∀ j, Commute A (Q j)) → balance A A * prepared U R=0 ∧
        ∀ v, Commute (balance A A) (localPair P Q v) :=
  ⟨prepared_ok u r,local_sharp p q,together r c U Q,
    fun _ x z a b => ⟨prepared_zero r x z,local_stays a b⟩⟩

end ClockFlow.Separated
