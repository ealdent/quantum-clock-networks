import Formal.ClockEpochBound

/-!
Port exchange is a linear involution. Conjugating a Born
input by it amounts to conjugating the effect. This gives
an equality for each sign, not just their average.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Epoch
open Readout Resonance Register Offset Apparatus Grouped

open BinarySign ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

variable {v : Mat (Z × Z)}
def flip : Operator (Z × Z) where
  toFun u p := u p.swap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def reflect (v : Mat (Z × Z)) : Mat (Z × Z) := fun x y => v x.swap y.swap

theorem reflected (M : Operator (Z × Z)) (x y : Z × Z) :
    mat (flip * M * flip) x y = mat M x.swap y.swap := by
  unfold mat
  rw [Subsingleton.elim (fun a b : Z × Z => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq (Z × Z)),LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply,Module.End.mul_apply,
    Module.End.mul_apply]
  have e : flip (fun z => if z = y then (1:ℂ) else 0) =
      (fun z => if z = y.swap then (1:ℂ) else 0) := by
    funext z
    change (if z.swap = y then (1:ℂ) else 0) = _
    simp only [Prod.swap_eq_iff_eq_swap]
  rw [e];rfl

theorem move_flip (M : Operator (Z × Z)) (v : Mat (Z × Z)) :
    BinaryStates.probability M (reflect v) = BinaryStates.probability (flip * M * flip) v := by
  rw [total,total]
  let e := Equiv.prodComm Z Z
  rw [← Equiv.sum_comp e (fun i => ∑ j, (mat (flip * M * flip) i j * v j i).re)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e (fun j => (mat (flip * M * flip) (e i) j * v j (e i)).re)]
  refine sum_congr rfl fun j _ => ?_
  rw [reflected];rfl

theorem anti (r : reflect v = -v) : op v * flip = -(flip * op v) := by
  apply LinearMap.ext
  intro u
  funext x
  change op v (flip u) x = -op v u x.swap
  rw [BinarySign.apply,BinarySign.apply,← Equiv.sum_comp (Equiv.prodComm Z Z)
    (fun y => v x y * flip u y),← sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  change v x y.swap * u y = _
  have g : v x y.swap = -v x.swap y := congrArg (fun M : Mat (Z × Z) => M x.swap y) r
  rw [g,neg_mul]

theorem flips (h : v.IsHermitian) (r : reflect v = -v) :
    flip * choice h * flip = 1 - choice h := by
  have e : (flip : Operator (Z × Z)) * flip = 1 := rfl
  rw [mul_assoc,BinarySign.complementary h (anti r),← mul_assoc,e,one_mul]

theorem other (h : State ρ) (T : Operator Z) :
    BinaryStates.probability (1-T) ρ = 1 - BinaryStates.probability T ρ := by
  simp only [BinaryStates.probability,map_sub,LinearMap.toMatrix'_one,sub_mul,one_mul,
    Matrix.trace_sub,h.normalized,Complex.sub_re,Complex.one_re]

end ClockNetwork.Epoch
