import Formal.ClockFiveDatesReturns

/-!
The five-cycle equals minus the leakage probability times the displacement from the center of the triangle circle. It adds a strictly positive correction to the three-port advantage.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}
open SignWindow (Orbit lag)
open LastWindow (Coordinates Witness Gap)
open LateSign (echo)
variable {l : ℕ}

theorem displacement (c : Coordinates f n w a b z) (p : 0 < j) (e : j < n+1) :
    chain (list f (n+1) j) =
      -((b^2:ℝ):ℂ) * (LateSign.triangle f (n+1) (n+1) - ((a^4:ℝ):ℂ)) := by
  have h : LateSign.triangle f (n+1) (n+1) =
      echo n a b z (n+1) * echo n a b z (n+1) * conj (echo n a b z (2*(n+1))) := by
    rw [c.triangles,two_mul]
    rfl
  have y : (-(a:ℂ))^n = (-(a:ℂ))^(n-1) * (-(a:ℂ)) := by
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ n by omega)]
  rw [coordinates c e,pair c.law.norm z p e,h,LateSign.return_value,
    LateSign.final_echo n c.law.norm,y]
  simp only [map_add,map_mul,map_pow,map_neg,Complex.conj_ofReal,Complex.ofReal_pow]
  ring

theorem correction (c : Coordinates f n w a b z) (p : 0 < j) (e : j < n+1) :
    signed (list f (n+1) j) =
      (1+b^2/9)*(LateSign.triangle f (n+1) (n+1)).im := by
  rw [signed,product c.source,displacement c p e]
  rw [Complex.div_im,Complex.mul_im,Complex.neg_im,Complex.neg_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,Complex.ofReal_im]
  norm_num
  ring

def boost (f : ℕ → X → ℂ) (t : ℕ) := 1 + (1-‖SignWindow.lag f t‖^2)/9
def score (f : ℕ → X → ℂ) (t : ℕ) :=
  1/2 + boost f t * |(LateSign.triangle f t t).im| / Real.sqrt 3

theorem formula (c : Coordinates f n w a b z) (p : 0 < j) (e : j < n+1) :
    1/2 + |signed (list f (n+1) j)|/Real.sqrt 3 = score f (n+1) := by
  rw [score,boost,← c.first,show 1-a^2 = b^2 by linarith [c.law.norm],correction c p e,
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1+b^2/9)]

theorem better (c : Coordinates f n w a b z) (q : Witness f (n+1)) :
    1/2 + |(LateSign.triangle f (n+1) (n+1)).im|/Real.sqrt 3 < score f (n+1) := by
  have k := (LastForm.interior c q.2).2.1
  rw [score,boost,← c.first,show 1-a^2=b^2 by linarith [c.law.norm]]
  rw [add_lt_add_iff_left,div_lt_div_iff_of_pos_right (by positivity : 0 < Real.sqrt 3)]
  exact lt_mul_of_one_lt_left (abs_pos.mpr q.2) (lt_add_of_pos_right _ (by positivity))

end ClockNetwork.FiveDates
