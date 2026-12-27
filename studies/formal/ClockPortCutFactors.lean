import Formal.ClockPortCutOrder

/-!
A signed cubic fixes the first side. Multiplication by one quadratic factor reverses the decision below its cut while preserving it above the cut.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortCut
open Readout Resonance Register Offset Apparatus Grouped

open PortPoly (Witness skew overlap quadratic)
open PortRead (Joint Reads Margin JointMargin SignTest)
open scoped Real
open Polynomial
variable {P : ℝ[X]} {m n : ℕ} {S : Set ℝ} {x y t : ℝ} {s : Finset ℝ}
variable {l : List ℝ}

def base (x : ℝ) : ℝ[X] := C (side x) * (quadratic * (1-C 2*X))

theorem initial (x : ℝ) : Witness 3 (base x) := by
  have h (u : ℝ) : (base x).eval u = side x * skew u := by
    simp only [base,eval_mul,eval_C,PortPoly.at_point,eval_sub,eval_one,eval_X,PortPoly.skew]
  constructor
  · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have b : (1-C (2:ℝ)*X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X.le))
    rw [PortPoly.degree_two]
    omega
  · intro p
    rw [h,h,PortPoly.skew,PortPoly.skew,PortPoly.overlap,PortPoly.overlap]
    ring
  simp [h,PortPoly.skew,PortPoly.overlap]

theorem first (x : ℝ) (h : t ∈ Set.Ioo (0:ℝ) (1/2)) : 0 < side x * (base x).eval t := by
  have b : 0 < t*(1-t)*(1-2*t) :=
    mul_pos (mul_pos h.1 (by linarith [h.2])) (by linarith [h.2])
  rw [base,eval_mul,eval_C,← mul_assoc,show side x * side x = 1 by
    unfold side;split <;> norm_num,one_mul,eval_mul,PortPoly.at_point,eval_sub,eval_one,
    eval_mul,eval_C,eval_X]
  exact b

theorem mono (h : x < y) (k : y < 1/2) : overlap x < overlap y := by
  unfold PortPoly.overlap
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1-x-y by linarith)]

def crossAt (t : ℝ) (P : ℝ[X]) := (quadratic - C (overlap t)) * P

theorem level (x : ℝ) : overlap x = overlap (minor x) := by
  by_cases h : x < 1/2
  · rw [left h]
  rw [right h,PortPoly.overlap,PortPoly.overlap]
  ring

theorem value (P : ℝ[X]) (t x : ℝ) :
    (crossAt t P).eval x = (overlap x - overlap t) * P.eval x := by
  rw [crossAt,eval_mul,eval_sub,PortPoly.at_point,eval_C]

theorem step (w : Witness n P) (t : ℝ) : Witness (2+n) (crossAt t P) := by
  constructor
  · refine natDegree_mul_le.trans (Nat.add_le_add ?_ w.degree)
    exact (natDegree_sub_le _ _).trans (max_le PortPoly.degree_two.le (by simp))
  · intro u
    rw [value,value,w.reverse,show PortPoly.overlap (1-u) = PortPoly.overlap u by unfold PortPoly.overlap;ring,mul_neg]
  rw [value,w.zero,mul_zero]

end ClockNetwork.PortCut
