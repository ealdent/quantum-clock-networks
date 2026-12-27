import ClockFlow.MirrorBoth

/-! Two unitary controls on a neutral qubit attain any allowed triple. The source, marginals and charge are fixed throughout. -/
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

theorem attainable (d : GroundRelation.density R) (u : U ∈ unitary (Operator I))
    (v : V ∈ unitary (Operator I)) (h : Commute U R) (k : Commute V R)
    (n : (U*V+V*U)*R=0) (w : region (bias a) (bias b) (bias c)) :
    ∃ D F : Operator Bool, D ∈ unitary (Operator Bool) ∧ F ∈ unitary (Operator Bool) ∧
      error U (hidden U D) (source R)=a ∧ error V (hidden V F) (source R)=b ∧
      error (U*V) (hidden U D*hidden V F) (source R)=c := by
  obtain ⟨D,F,x,y,i,j,l,_⟩ := four d u v h k n w w
  exact ⟨D,F,x,y,i,j,l⟩

theorem charged (d : GroundRelation.density R) (u : U ∈ unitary (Operator I))
    (v : V ∈ unitary (Operator I)) (h : Commute U R) (k : Commute V R)
    (n : (U*V+V*U)*R=0) (w : region (bias a) (bias b) (bias c))
    (t : A.IsHermitian) (x : Commute A R) (y : Commute A U) (z : Commute A V) :
    ∃ C E : Operator (I × Bool), C ∈ unitary (Operator (I × Bool)) ∧
      E ∈ unitary (Operator (I × Bool)) ∧ balance A (here Bool A)*source R=0 ∧
      Commute (balance A (here Bool A)) (remote I C) ∧
      Commute (balance A (here Bool A)) (remote I E) ∧
      error U C (source R)=a ∧ error V E (source R)=b ∧ error (U*V) (C*E) (source R)=c := by
  obtain ⟨D,F,i,j,g⟩ := attainable d u v h k n w
  exact ⟨_,_,valid u i,valid v j,(stationary t x d).1,conserving y D,conserving z F,g⟩

end ClockFlow.MirrorRegion
