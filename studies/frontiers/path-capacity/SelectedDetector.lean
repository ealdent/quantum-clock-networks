import Frontiers.path_capacity.extensions.SelectedCompression

/-! A receiver may measure on the occupied subspace and assign the entire orthogonal complement to the second outcome. Both effects are positive on the full physical space. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

namespace Doublet
variable (C : Clock d) (e : Fin 2 ≃ C.active)

def lift (F : CMat (Fin 2)) := embed C e * F * (embed C e)ᴴ

theorem outside : (1 - embed C e * (embed C e)ᴴ).PosSemidef := by
  let P := embed C e * (embed C e)ᴴ
  have t : P * P = P := by
    unfold P
    rw [Matrix.mul_assoc,
      ← Matrix.mul_assoc (embed C e)ᴴ,iso,Matrix.one_mul]
  have a : Pᴴ = P := by simp [P]
  have b := posSemidef_self_mul_conjTranspose (1-P)
  rw [conjTranspose_sub,conjTranspose_one,a,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,t,sub_self,sub_zero] at b
  exact b

theorem complete {F G : CMat (Fin 2)} (g : G.PosSemidef) (h : F + G = 1) :
    (1 - lift C e F).PosSemidef := by
  have m : lift C e F + lift C e G = embed C e * (embed C e)ᴴ := by
    rw [lift,lift,← Matrix.add_mul,← Matrix.mul_add,h,Matrix.mul_one]
  have z := (outside C e).add (g.mul_mul_conjTranspose_same (embed C e))
  change ((1 - embed C e * (embed C e)ᴴ) + lift C e G).PosSemidef at z
  rw [← m,sub_add_eq_sub_sub,sub_add_cancel] at z
  exact z

theorem lift_value (F : CMat (Fin 2)) (t : Interval) :
    value (lift C e F) (C.source.average (Measure.dirac t)) =
      value F ((small C e).source.average (Measure.dirac t)) := by
  have w {n : ℕ} (D : Clock n) : D.source.average (Measure.dirac t) = D.source.state t := by
    ext i j
    simp [Source.average]
  rw [w,w,← lift_state C e,value,value,lift]
  have z (A : CMat (Fin 2)) :
      (embed C e * F * (embed C e)ᴴ * (embed C e * A * (embed C e)ᴴ)).trace =
      (F*A).trace := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (embed C e * F),
      iso,Matrix.mul_one,Matrix.trace_mul_comm _ (embed C e)ᴴ,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,iso,Matrix.one_mul]
  rw [z]

theorem lift_score {F G : CMat (Fin 2)} (h : F+G=1) :
    let a := Measure.dirac start
    let b := Measure.dirac finish
    score (C.source.average a) (C.source.average b) (lift C e F) (1-lift C e F) =
    score ((small C e).source.average a) ((small C e).source.average b) F G := by
  intro a b
  have k : lift C e F + (1-lift C e F) = 1 := by abel
  rw [identity a b _ k,identity a b _ h,lift_value,lift_value]

end Doublet

end
end ChosenDate
