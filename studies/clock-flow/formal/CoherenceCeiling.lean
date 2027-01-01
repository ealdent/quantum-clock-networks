import ClockFlow.CoherenceLift

/-! A trace comparison with the erased state gives an upper bound
on every test, including collective measurements on all three registers. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

theorem trace_limit {S : Operator (I × L)} (k : Tag.complete K) (s : Symmetry S)
    (j : Symmetry J) (c : Commute J R) (r : GroundRelation.density R)
    {G : Operator (I × L)} (g : effect G) :
    (2*(dot (archive K R) G-dot (erase S (archive K R)) G))^2 ≤
      1-dot R (((stack K)ᴴ*S*stack K)*J)^2 := by
  let T := CFC.sqrt R
  have t : T*Tᴴ=R := root_gram r.1.nonneg
  have a : archive K T*(archive K T)ᴴ=archive K R := by rw [lift_gram k,t]
  have b : (S*archive K (J*T))*(S*archive K (J*T))ᴴ=S*archive K R*S := by
    rw [conjTranspose_mul,s.herm.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc S _ (archive K _)ᴴ,lift_gram k,
      conjTranspose_mul,j.herm.eq,← Matrix.mul_assoc,Matrix.mul_assoc J T,t,
      c.eq,Matrix.mul_assoc R J,j.sq,Matrix.mul_one]
  have h := Recall.sign_bound g (archive K T) (S*archive K (J*T))
  rw [gram_weight (by rw [a]; exact archive_density k r : GroundRelation.density
        (archive K T*(archive K T)ᴴ)),
    gram_weight (by rw [b]; exact turn_density s (archive_density k r) : GroundRelation.density
        ((S*archive K (J*T))*(S*archive K (J*T))ᴴ)),
    a,b,inner k,t] at h
  rw [erase_gap]
  linarith

theorem ceiling (p : IsStarProjection P) (u : U ∈ unitary (Operator I))
    (r : GroundRelation.density R) (c : Commute P R) {G : Operator (I × Slots)}
    (g : effect G) :
    (2*(dot (archive (actual P U) R) G-
      dot (erase (Answer.reflect (system P)) (archive (actual P U) R)) G))^2 ≤
        disagree P U R*(2-disagree P U R) := by
  have h := trace_limit (actual_ok p u) (Answer.mirror (system_sharp p)) (Answer.mirror p)
    (Answer.reflect_commutes.mpr c) r g
  have d := Answer.reflect_commutes.mpr
    ((Commute.one_right P).sub_right (closed_first p (other_sharp p u)).symm)
  rw [on_input p u,d.eq,Matrix.mul_assoc _ (Answer.reflect P),(Answer.mirror p).sq,
    Matrix.mul_one,dot_symm R (1-_),dot_sub,dot_symm 1,dot_symm (gapEffect _ _),
    dot_max,mass,r.2,Complex.one_re,← static_reading p u r.1.nonneg] at h
  linarith

end ClockFlow.Coherence
