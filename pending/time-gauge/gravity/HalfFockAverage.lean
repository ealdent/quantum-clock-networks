import HalfFockDerivative
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Gaussian averaging in a single smooth direction
Each polynomial and all of its moments are integrable. Closure under
averaging follows by expanding each linear coordinate on the line.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace MeasureTheory
open scoped Real ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000

namespace Line

def rho (t : ℝ) : ℝ := Real.sqrt ((1/2)/π) * Real.exp (-(1/2)*t^2)

theorem rho_pos (t : ℝ) : 0 < rho t := by
  unfold rho
  positivity

theorem rho_deriv (t : ℝ) : HasDerivAt rho (-(t*rho t)) t := by
  convert (((hasDerivAt_id' t).fun_pow 2).const_mul (-(1/2:ℝ))).exp.const_mul
    (Real.sqrt ((1/2)/π)) using 1
  rw [rho]
  norm_num
  ring

theorem mass : (∫ t, rho t) = 1 := by
  have hp := Real.pi_pos
  have e : (1/2)/π * (π/(1/2)) = 1 := by field_simp
  unfold rho
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity), e, Real.sqrt_one]

def weight (n : ℕ) (t : ℝ) : ℂ := ((t^n * rho t : ℝ) : ℂ)

theorem weight_zero (t : ℝ) : weight 0 t = (rho t:ℂ) := by simp [weight]

theorem weight_succ (n : ℕ) (t : ℝ) : weight (n+1) t = weight n t * t := by
  simp only [weight,Complex.ofReal_mul,Complex.ofReal_pow,pow_succ]
  ring

theorem weight_integrable (n : ℕ) : Integrable (weight n) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)
    (s := (n:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have r : Integrable (fun t : ℝ => t^n * rho t) := by
    apply (h.const_mul (Real.sqrt ((1/2)/π))).congr
    filter_upwards with t
    simp only [rho,Real.rpow_natCast]
    ring
  exact r.ofReal

def term (u : R) (n : ℕ) (p : P) (h : R) (t : ℝ) : ℂ :=
  weight n t * p.val (h+t • u)

theorem term_step (u : R) (n : ℕ) (f : R) (p : P) (h : R) (t : ℝ) :
    term u n (field f * p) h t =
      B f h * term u n p h t + B f u * term u (n+1) p h t := by
  change weight n t * (B f (h+t • u) * p.val (h+t • u)) = _
  rw [B_add,B_smul,term,term,weight_succ]
  ring

theorem integrable (u : R) (h : R) (p : P) (n : ℕ) : Integrable (term u n p h) := by
  induction p using polys_induction generalizing n with
  | constant z => exact (weight_integrable n).mul_const z
  | add p q ih ik =>
    convert (ih n).add (ik n) using 1
    funext t
    exact mul_add _ _ _
  | step f p ih =>
    convert ((ih n).const_mul (B f h)).add ((ih (n+1)).const_mul (B f u)) using 1
    funext t
    exact term_step _ _ _ _ _ _

def raw (u : R) (n : ℕ) (p : P) (h : R) := ∫ t, term u n p h t

theorem raw_step (u : R) (n : ℕ) (f : R) (p : P) (h : R) :
    raw u n (field f * p) h = B f h * raw u n p h + B f u * raw u (n+1) p h := by
  unfold raw
  simp_rw [term_step]
  rw [integral_add ((integrable u h p n).const_mul (B f h))
    ((integrable u h p (n+1)).const_mul (B f u)),integral_const_mul,integral_const_mul]

theorem raw_add (u : R) (n : ℕ) (p q : P) (h : R) :
    raw u n (p+q) h = raw u n p h + raw u n q h := by
  have e : term u n (p+q) h = fun t => term u n p h t + term u n q h t :=
    funext fun _ => mul_add _ _ _
  rw [raw,e,integral_add (integrable _ _ _ _) (integrable _ _ _ _)]
  rfl

theorem raw_lit (u : R) (n : ℕ) (z : ℂ) : raw u n (lit z) = fun _ => (∫ t, weight n t) * z := by
  funext h
  exact integral_mul_const z (weight n)

theorem raw_mem (u : R) (p : P) (n : ℕ) : raw u n p ∈ polys := by
  induction p using polys_induction generalizing n with
  | constant z => rw [raw_lit]; exact constant_mem _
  | add p q ih ik =>
    rw [show raw u n (p+q) = raw u n p + raw u n q from funext (raw_add _ _ _ _)]
    exact polys.add_mem (ih _) (ik _)
  | step f p ih =>
    rw [show raw u n (field f*p) =
      B f * raw u n p + (fun _ => B f u) * raw u (n+1) p from funext (raw_step _ _ _ _)]
    exact polys.add_mem (polys.mul_mem (B_mem _) (ih _))
      (polys.mul_mem (constant_mem _) (ih _))

def moment (u : R) (n : ℕ) : Module.End ℂ P where
  toFun p := ⟨_,raw_mem u p n⟩
  map_add' p q := ext (raw_add _ _ _ _)
  map_smul' c p := by
    apply ext
    intro h
    change raw u n (c • p) h = c * raw u n p h
    rw [raw,raw,← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => mul_left_comm _ _ _

theorem moment_val (u : R) (n : ℕ) (p : P) (h : R) :
    (moment u n p).val h = ∫ t, term u n p h t := rfl

theorem moment_step (u : R) (n : ℕ) (f : R) (p : P) :
    moment u n (field f*p) = field f * moment u n p + B f u • moment u (n+1) p :=
  ext (raw_step _ _ _ _)

theorem moment_d (u f : R) (p : P) (n : ℕ) :
    moment u n (d f p) = d f (moment u n p) := by
  induction p using polys_induction generalizing n with
  | constant z =>
    have e : moment u n (lit z) = lit ((∫ t, weight n t) * z) := Subtype.ext (raw_lit _ _ _)
    rw [d_lit,map_zero,e,d_lit]
  | add p q ih ik => rw [map_add,map_add,map_add,map_add,ih,ik]
  | step g p ih => rw [d_step,map_add,map_smul,moment_step,moment_step,map_add,d_step,
      map_smul,ih,ih,add_assoc]

#print axioms integrable
#print axioms moment_d
end Line
end ADM.Quantum.HalfFock
