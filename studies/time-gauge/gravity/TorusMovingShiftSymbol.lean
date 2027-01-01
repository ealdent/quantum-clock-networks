import TorusMovingShiftBase

/-! # Principal symbols in the shift pairing

The formal transpose of twice the trace correction is the negative
principal scalar curvature variation. Symmetry of J suffices. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace Wheeler
open TorusStaticKin (lap hess correction)
open TorusLapse (Cap)
open Finset
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z z' : Q} {J J' : Tensor R} {a a' b : R} {ε δ m : ℝ}
variable {X B B' U A : Tensor R} {Y Y' : Vec R} {f y : R} {K : ℝ}
open Corrector (Bound)

namespace Shift

def P (J : Tensor R) := correctorSymbol 1 J

theorem P_jet (h : ∀ i j, Bound True (J i j) K) (i j k l : I) :
    Bound True (P J i j k l) (4*K^2) := by
  rw [P,correctorSymbol,one_mul,show 4*K^2 = 2*K*K+2*K*K by ring]
  exact ((h i j).mul (h k l)).sub ((h i k).mul (h j l))

theorem correction_eq (J : Tensor R) (f : R) (i j : I) :
    correction J f i j = ∑ k, ∑ l, P J i j k l * hess f k l := by
  have t := correctorSymbol_apply 1 J f i j
  rwa [one_smul] at t

theorem average (z : Q) (f : R) (T : Tensor R) :
    avg (pair (gaugePart z f) T) =
      1/2 * ∑ i, ∑ j, ∑ k, ∑ l,
        avg (P (g z).b i j k l * hess f k l * T i j) := by
  rw [gaugePart,LatticeLift.rate_pair,map_smul,smul_eq_mul]
  simp only [pair,correction_eq,sum_mul,map_sum]

private theorem exchange (a : I → I → I → I → R) :
    (∑ i, ∑ j, ∑ k, ∑ l, a i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, a i j k l := by
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]

theorem curvature (hj : Sym J) (X : Tensor R) :
    LinearRic J X = -(∑ i, ∑ j, ∑ k, ∑ l, P J i j k l * hess (X i j) k l) := by
  rw [LinearRic,exchange]
  simp only [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [P,correctorSymbol,one_mul,hj k i,hj l j]
  change _ = -(_ * chart.d k (chart.d l (X i j)))
  ring

def stretch (V : Vec R) (y : R) : Tensor R := fun i j => V j * chart.d i y

theorem decompose (hd : Sym B) (X : Tensor R) (Y : Vec R) :
    avg (pair B (lie chart Y X)) =
    ∑ r, (avg (pair B (Y r • dT chart r X)) +
      avg (pair B (stretch (X r) (Y r))) +
      avg (pair B (stretch (transpose X r) (Y r)))) := by
  have e (r : I) : pair B (stretch (transpose X r) (Y r)) =
      pair B (transpose (stretch (transpose X r) (Y r))) := by
    rw [pair_transpose,sym_transpose hd]
  conv_rhs =>
    enter [2,r]
    rw [e r]
  simp only [pair,lie,stretch,transpose,dT,Pi.smul_apply,smul_eq_mul,mul_sum,mul_add,
    map_sum,map_add,sum_add_distrib]
  have t (u : I → I → I → ℝ) :
      (∑ i, ∑ j, ∑ r, u i j r) = ∑ r, ∑ i, ∑ j, u i j r := by
    conv_lhs =>
      enter [2,i]
      rw [sum_comm]
    rw [sum_comm]
  congr 1
  · congr 1 <;> apply t
  apply t

#print axioms average
#print axioms curvature
#print axioms decompose

end Shift

end ADM.Quantum.Motion.Moving
