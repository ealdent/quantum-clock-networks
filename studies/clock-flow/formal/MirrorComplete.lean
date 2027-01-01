import ClockFlow.MirrorThreshold

/-! A complete test of the three probabilities, with necessity for every finite extension and attainment on one fixed pure source. -/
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

def click (K T : L → Operator I) (U : Operator I) (C : Operator J) (S : Operator (I × J)) :=
  Answer.dot (rival K T C S) (PhaseLaw.reject K T U)

def fit (J : Type*) [Fintype J] [DecidableEq J] (K T : L → Operator I) (U V R : Operator I)
    (a b c : ℝ) :=
  ∃ (S : Operator (I × J)) (C E : Operator J), GroundRelation.density S ∧ forget S=R ∧
    C ∈ unitary (Operator J) ∧ E ∈ unitary (Operator J) ∧
    click K T U C S=a ∧ click K T V E S=b ∧ click K T (U*V) (C*E) S=c

omit [DecidableEq L] in
theorem necessary (u : U ∈ unitary (Operator I)) (v : V ∈ unitary (Operator I))
    (n : (U*V+V*U)*R=0) (k : complete K) (t : complete T)
    (x : fit J K T U V R a b c) : region (bias a) (bias b) (bias c) := by
  obtain ⟨S,C,E,s,h,i,j,rfl,rfl,rfl⟩ := x
  unfold click
  rw [MirrorOrder.probability k t u s.1.nonneg,MirrorOrder.probability k t v s.1.nonneg,
    MirrorOrder.probability k t ((unitary _).mul_mem u v) s.1.nonneg]
  exact (bound s u v i j (by rwa [h])).1

omit [DecidableEq L] in
theorem classification (d : GroundRelation.density R) (u : U ∈ unitary (Operator I))
    (v : V ∈ unitary (Operator I)) (h : Commute U R) (g : Commute V R)
    (n : (U*V+V*U)*R=0) (k : complete K) (t : complete T) :
    fit (I × Bool) K T U V R a b c ↔ region (bias a) (bias b) (bias c) := by
  refine ⟨necessary u v n k t,?_⟩
  intro w
  obtain ⟨D,F,x,y,i,j,l⟩ := attainable d u v h g n w
  obtain ⟨s,e⟩ := source_ok d
  refine ⟨_,_,_,s,e,valid u x,valid v y,?_,?_,?_⟩
  · exact (MirrorOrder.probability k t u s.1.nonneg _).trans i
  · exact (MirrorOrder.probability k t v s.1.nonneg _).trans j
  exact (MirrorOrder.probability k t ((unitary _).mul_mem u v) s.1.nonneg _).trans l

end ClockFlow.MirrorRegion
