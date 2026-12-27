import ClockFlow.MirrorRealize

/-! Convert an error budget on the individual commands to a sharp guarantee for their product. -/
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

theorem second_moment (h : region p q r) : (p+q)^2≤2*(1-r) := by
  have e := sub_nonneg.mpr h.1
  have f := sub_nonneg.mpr h.2.1
  have k := h.2.2
  have j : 2*(r+p*q)≤(1-p^2)+(1-q^2) := by
    nlinarith [sq_nonneg ((1-p^2)-(1-q^2))]
  linarith

theorem guarantee (h : region (bias a) (bias b) (bias c)) : (1-a-b)^2≤c := by
  have k := second_moment h
  unfold bias at k
  linarith

theorem calibration (h : region (bias a) (bias b) (bias c))
    (x : a≤p) (y : b≤p) (z : p≤1/2) : (1-2*p)^2≤c := by
  have n : 0≤1-2*p := by linarith
  exact le_trans (pow_le_pow_left₀ n (by linarith : 1-2*p≤1-a-b) 2) (guarantee h)

theorem feasible (x : 0≤p) (y : p≤1) : region (bias p) (bias p) (bias ((1-2*p)^2)) := by
  have k : bias p^2≤1 := by
    unfold bias
    nlinarith
  refine ⟨k,k,?_⟩
  unfold bias
  exact le_of_eq (by ring)

theorem mean (h : region (bias a) (bias b) (bias c)) : 1/4≤(a+b+c)/3 := by
  nlinarith [guarantee h,sq_nonneg (a+b-1/2)]

theorem worst (h : region (bias a) (bias b) (bias c)) : 1/4≤max a (max b c) := by
  have t := mean h
  have i : a≤max a (max b c) := le_max_left _ _
  have j : b≤max a (max b c) := le_max_of_le_right (le_max_left _ _)
  have k : c≤max a (max b c) := le_max_of_le_right (le_max_right _ _)
  linarith

theorem optimum : region (bias (1/4)) (bias (1/4)) (bias (1/4)) := by
  norm_num [region,bias]

end ClockFlow.MirrorRegion
