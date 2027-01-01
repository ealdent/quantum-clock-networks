import ClockFlow.MirrorDials

/-! The same controls serve both product tests with no further constraint beyond the two Gram inequalities. -/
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

variable {t : ℝ}

def fixed (p : ℝ) := spin p (radius p)

def tuned (q : ℝ) (z w : ℂ) := dial z*fixed q*dial w

theorem fixed_ok (a : p^2≤1) : fixed p ∈ unitary (Operator Bool) := by
  apply spin_unit
  rw [Complex.normSq_ofReal]
  nlinarith [radius_sq a]

theorem two (h : region p q r) (k : region p q t) :
    ∃ D F : Operator Bool, D ∈ unitary (Operator Bool) ∧ F ∈ unitary (Operator Bool) ∧
      (D false false).re=p ∧ (F false false).re=q ∧
      -((D*F) false false).re=r ∧ -((F*D) false false).re=t := by
  obtain ⟨z,x,i⟩ := choose_phase h
  obtain ⟨w,y,j⟩ := choose_phase k
  have g := (unitary _).mul_mem ((unitary _).mul_mem (dial_valid x) (fixed_ok h.2.1))
    (dial_valid y)
  refine ⟨fixed p,tuned q z w,fixed_ok h.1,g,rfl,?_,?_,?_⟩
  · simp [tuned,dial,fixed,spin]
  · rw [i]
    simp [Matrix.mul_apply,tuned,dial,fixed,spin]
    ring
  rw [j]
  simp [Matrix.mul_apply,tuned,dial,fixed,spin]
  ring

theorem four (d : GroundRelation.density R) (u : U ∈ unitary (Operator I))
    (v : V ∈ unitary (Operator I)) (h : Commute U R) (k : Commute V R)
    (n : (U*V+V*U)*R=0) (w : region (bias a) (bias b) (bias c))
    (g : region (bias a) (bias b) (bias t)) :
    ∃ D F : Operator Bool, D ∈ unitary (Operator Bool) ∧ F ∈ unitary (Operator Bool) ∧
      error U (hidden U D) (source R)=a ∧ error V (hidden V F) (source R)=b ∧
      error (U*V) (hidden U D*hidden V F) (source R)=c ∧
      error (V*U) (hidden V F*hidden U D) (source R)=t := by
  obtain ⟨D,F,x,y,i,j,l,m⟩ := two w g
  refine ⟨D,F,x,y,?_,?_,?_,?_⟩
  · have z := (single d u h x).trans i
    unfold bias at z
    linarith
  · have z := (single d v k y).trans j
    unfold bias at z
    linarith
  · have z := (product d u v h k n x y).trans l
    unfold bias at z
    linarith
  have z := (product d v u k h (by rwa [add_comm]) y x).trans m
  unfold bias at z
  linarith

end ClockFlow.MirrorRegion
