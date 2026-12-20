import Formal.ClockSevenStepsWeights

/-!
Each row is a positive linear combination of the response values for one population. For every allowed monomial the two sums over opposite population sides coincide exactly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SevenSteps
open Readout Resonance Register Offset Apparatus Grouped

open PortCut (candidates Ordered)
open PortPoly (skew)
open LagMoment (Terms)
open BlindStep (Reads Physical)
open scoped Real
variable {a e n : ℕ} {i : Fin 4} {j : Fin 7} {t p δ : ℝ}
variable {f g : ℝ → ℝ → ℝ} {S T : Set ℝ}

def population : Fin 4 → ℝ := ![1/10,4/5,3/10,3/5]
def family := candidates [1/10,4/5,3/10,3/5]

def row (δ : ℝ) (f : ℝ → ℝ → ℝ) (i : Fin 4) :=
  seven (fun j => (weight i j:ℝ) * f (population i) (δ * value j))

theorem rate (i : Fin 4) : PortPoly.overlap (population i) = (radius i:ℝ)/100 := by
  fin_cases i <;> norm_num [population,PortPoly.overlap,radius]

theorem eval (c δ : ℝ) (a e : ℕ) (i : Fin 4) :
    row δ (LagMoment.term c a e) i = c * (δ^e / 100^a) * (moment a e i:ℝ) := by
  simp only [row,seven,LagMoment.term,rate,div_pow,mul_pow,moment,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  ring

theorem linear (δ : ℝ) (f g : ℝ → ℝ → ℝ) (i : Fin 4) :
    row δ (fun p u => f p u + g p u) i = row δ f i + row δ g i := by
  simp only [row,seven,mul_add]
  ring

theorem balance (δ : ℝ) (w : Terms n f) (k : n ≤ 11) :
    row δ f 0 + row δ f 2 = row δ f 1 + row δ f 3 := by
  induction w with
  | @one c a e m h q b =>
    simp only [eval,← mul_add,← Nat.cast_add,exact_moments h q (by omega)]
  | add _ _ r s =>
    rw [linear,linear,linear,linear]
    linarith only [r k,s k]

theorem preserve (δ : ℝ) (i : Fin 4) (g : ∀ j,
    0 < skew (population i) * f (population i) (δ * value j)) :
    0 < skew (population i) * row δ f i := by
  have h (j : Fin 7) :
      0 < skew (population i) * ((weight i j:ℝ) * f (population i) (δ * value j)) := by
    rw [mul_left_comm]
    exact mul_pos (by exact_mod_cast positive i j) (g j)
  simp only [row,seven,mul_add]
  exact add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (h 0) (h 1)) (h 2)) (h 3))
    (h 4)) (h 5)) (h 6)

end ClockNetwork.SevenSteps
