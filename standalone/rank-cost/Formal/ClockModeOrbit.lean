import Formal.ClockModeElement

/-!
A necessary condition on every von Neumann solution for the given
Hamiltonian. Equal gaps force exactly the same complex phase advance,
regardless of the proposed duration.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Readout
open Complex (I)

def Solves (D : ℝ → Twin (Basis n q)) :=
  ∀ τ x y, HasDerivAt (fun s => D s x y) (-I * bracket (D τ) x y) τ

def Follows (C : ZMod n → Twin (Basis n q)) :=
  ∃ D : ℝ → Twin (Basis n q), Solves D ∧ D 0 = C 0 ∧ ∀ t, ∃ τ, D τ = C t

variable (a b : Wave n q) (D : Twin (Basis n q))

theorem element_left (r : ℝ) (h : H a = (r:ℂ) • a) :
    element a b (leftAction D) = r * element a b D := by
  rw [element,element,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc]
  exact congrArg (fun z => z*b y) (eigen_dot a (fun x => D x y) r h)

theorem element_right (r : ℝ) (h : H b = (r:ℂ) • b) :
    element a b (rightAction D) = r * element a b D := by
  rw [row_sum,row_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm (↑r:ℂ)]
  congr 1
  have k := (hermitian (fun y => conj (D x y)) b).symm
  rw [h] at k
  change dot _ b = dot _ (fun y => ↑r * b y) at k
  rw [scaled_dot] at k
  simpa only [dot,starRingEnd_self_apply,rightAction] using k

theorem element_bracket (r s : ℝ) (h : H a = (r:ℂ) • a) (k : H b = (s:ℂ) • b) :
    element a b (bracket D) = ↑(r-s) * element a b D := by
  have p : element a b (bracket D) =
      element a b (leftAction D) - element a b (rightAction D) := by
    simp only [element,bracket,mul_sub,sum_sub_distrib,sub_mul]
  rw [p,element_left a b D r h,element_right a b D s k,Complex.ofReal_sub,sub_mul]

theorem element_derivative (U : ℝ → Twin (Basis n q)) (d : Solves U)
    (r s : ℝ) (h : H a = (r:ℂ) • a) (k : H b = (s:ℂ) • b) (τ : ℝ) :
    HasDerivAt (fun t => element a b (U t)) (I * ↑(s-r) * element a b (U τ)) τ := by
  have p := HasDerivAt.fun_sum (u:=univ) fun y _ =>
    (HasDerivAt.fun_sum (u:=univ) fun x _ => (d τ x y).const_mul (conj (a x))).mul_const (b y)
  have lin : I * ↑(s-r) * element a b (U τ) = -I * element a b (bracket (U τ)) := by
    rw [element_bracket _ _ _ r s h k,Complex.ofReal_sub,Complex.ofReal_sub]
    ring
  rw [lin]
  convert p using 1
  simp only [element,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem rotation_rule (F : ℝ → ℂ) (r : ℝ)
    (h : ∀ t, HasDerivAt F (I*r*F t) t) (τ : ℝ) :
    F τ = rotation r τ * F 0 := by
  let g := fun s => rotation (-r) s * F s
  have k (s) : HasDerivAt g 0 s := by
    convert (rotate_derivative (-r) s).mul (h s) using 1
    rw [Complex.ofReal_neg]; ring
  have p := is_const_of_deriv_eq_zero (f:=g) (fun t => (k t).differentiableAt)
    (fun t => (k t).deriv) τ 0
  have z : rotation (-r) 0 = 1 := by simp [rotation]
  have t : rotation r τ * rotation (-r) τ = 1 := by
    rw [rotation,rotation,neg_mul,Complex.ofReal_neg,neg_mul,Complex.exp_neg,
      mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  unfold g at p
  rw [z,one_mul] at p
  rw [← p,← mul_assoc,t,one_mul]

theorem same_rate (U : ℝ → Twin (Basis n q)) (d : Solves U)
    (r s : ℝ) (h : H a = (r:ℂ) • a) (k : H b = (s:ℂ) • b) (τ : ℝ) :
    element a b (U τ) = rotation (s-r) τ * element a b (U 0) :=
  rotation_rule _ _ (element_derivative a b U d r s h k) τ

end ClockNetwork.Resonance
