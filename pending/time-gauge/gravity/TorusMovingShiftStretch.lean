import TorusMovingShiftSymbol

/-! # The two terms of the Lie derivative that differentiate the shift

An additional antisymmetry kills the second derivative of the shift that
would otherwise be introduced by moving one derivative off the scalar. -/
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

theorem skew_parts (T : I → I → R) (ht : ∀ i l, T l i = -T i l) (u y : R) :
    (∑ i, ∑ l, avg (T i l * chart.d l u * chart.d i y)) =
      -(∑ i, ∑ l, avg (chart.d l (T i l) * chart.d i y * u)) := by
  have e (i l : I) : avg (T i l * chart.d l u * chart.d i y) =
      -avg (T i l * chart.d l (chart.d i y) * u) -
        avg (chart.d l (T i l) * chart.d i y * u) := by
    rw [mul_right_comm,LatticeGauge.parts,Derivation.leibniz,
      smul_eq_mul,smul_eq_mul,add_mul,map_add,mul_comm (chart.d i y)]
    ring
  let F (i l : I) := avg (T i l * chart.d l (chart.d i y) * u)
  have he : (∑ i, ∑ l, F i l) = -(∑ i, ∑ l, F i l) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
    dsimp only [F]
    rw [ht i l,chart.commute i l,
      show (-T i l) * chart.d l (chart.d i y) * u =
        -(T i l * chart.d l (chart.d i y) * u) by ring,map_neg,neg_neg]
  have hz : (∑ i, ∑ l, F i l) = 0 := by linarith
  dsimp only [F] at hz
  simp only [e,sum_sub_distrib,sum_neg_distrib,hz,neg_zero,zero_sub]

theorem skew_bound (T : I → I → R) (ht : ∀ i l, T l i = -T i l)
    (hd : ∀ i l, L (chart.d l (T i l)) ≤ m)
    (hy : ∀ x i, |eval x (chart.d i y)| ≤ ε) (u : R) :
    |∑ i, ∑ l, avg (T i l * chart.d l u * chart.d i y)| ≤ 9*ε*m*L u := by
  rw [skew_parts T ht,abs_neg,show 9*ε*m*L u = 3*(3*(ε*m*L u)) by ring]
  refine sum_bound fun i => sum_bound fun l => ?_
  refine (L_cs _ _).trans (mul_le_mul_of_nonneg_right ?_ (L_nonneg _))
  rw [mul_comm]
  exact mul_entry (fun x => hy x i) (hd i l)

theorem stretch_bound {V : Vec R} {x : ℝ} (hj : ∀ i j, Bound True ((g z).b i j) K)
    (hv : ∀ i, L (V i) ≤ x) (dv : ∀ i j, L (chart.d j (V i)) ≤ x)
    (hy : ∀ t i, |eval t (chart.d i y)| ≤ ε) (f : R) :
    |avg (pair (gaugePart z f) (stretch V y))| ≤
      324*K^2*ε*W (grad chart f)*x := by
  have hx := (L_nonneg _).trans (hv 0)
  have he := (abs_nonneg _).trans (hy 0 0)
  let T (j k i l : I) := P (g z).b i j k l * V j
  have ha (j k i l : I) : T j k l i = -T j k i l := by
    dsimp only [T,P]
    rw [correctorSymbol_swap (g z).sb 1 i j k l]
    ring
  have hd (j k i l : I) : L (chart.d l (T j k i l)) ≤ 8*K^2*x := by
    have hp := P_jet hj i j k l
    unfold T
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (V j)]
    refine (L_add _ _).trans ((add_le_add (mul_entry hp.1 (dv j l))
      (mul_entry (fun t => hp.2 trivial t l) (hv j))).trans_eq ?_)
    ring
  have e (i j k l : I) :
      P (g z).b i j k l * hess f k l * stretch V y i j =
        T j k i l * chart.d l (chart.d k f) * chart.d i y := by
    rw [show hess f k l = chart.d l (chart.d k f) from chart.commute k l f]
    dsimp only [T,stretch]
    ring
  rw [average,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    show 324*K^2*ε*W (grad chart f)*x =
      1/2*(3*(3*(9*ε*(8*K^2*x)*W (grad chart f)))) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sum_comm]
  refine sum_bound fun j => ?_
  rw [sum_comm]
  refine sum_bound fun k => ?_
  simp only [e]
  exact (skew_bound (T j k) (ha j k) (hd j k) hy (chart.d k f)).trans
    (mul_le_mul_of_nonneg_left (L_d f k) (by positivity))

#print axioms skew_parts
#print axioms stretch_bound

end Shift

end ADM.Quantum.Motion.Moving
