import HalfVarianceMoment
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.SMul

/-! # A polynomial in the variance, determined without a presentation -/
noncomputable section
namespace ADM.Quantum.HalfFock.Variance
open TorusSpace Polynomial
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

theorem square_ext {p q : ℂ[X]} (h : ∀ a : ℝ, p.eval ((a:ℂ)^2) = q.eval ((a:ℂ)^2)) :
    p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℂ))).mono
  rintro _ ⟨n,rfl⟩
  simpa only [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg n),Complex.ofReal_natCast]
    using h (Real.sqrt n)

private theorem polynomial_exists (p : P) :
    ∃ r : ℂ[X], ∀ a : ℝ, r.eval ((a:ℂ)^2) = moment a p := by
  induction p using wick_induction with
  | constant z => exact ⟨C z,fun a => by rw [moment_lit,eval_C]⟩
  | add p q ih ik =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := ik
    exact ⟨r+s,fun a => by rw [eval_add,hr,hs,map_add]⟩
  | scale z p ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨z • r,fun a => by rw [eval_smul,hr,map_smul]⟩
  | step f p ih =>
    obtain ⟨r,hr⟩ := ih
    exact ⟨X*r,fun a => by rw [eval_mul,eval_X,hr,moment_step]⟩

def poly : P →ₗ[ℂ] ℂ[X] where
  toFun p := (polynomial_exists p).choose
  map_add' p q := by
    apply square_ext
    intro a
    rw [(polynomial_exists _).choose_spec,eval_add,(polynomial_exists _).choose_spec,
      (polynomial_exists _).choose_spec,map_add]
  map_smul' z p := by
    apply square_ext
    intro a
    rw [(polynomial_exists _).choose_spec,eval_smul,(polynomial_exists _).choose_spec,
      map_smul,RingHom.id_apply]

theorem poly_eval (p : P) (a : ℝ) : (poly p).eval ((a:ℂ)^2) = moment a p :=
  (polynomial_exists p).choose_spec a

theorem poly_sqrt (p : P) {t : ℝ} (ht : 0 ≤ t) :
    (poly p).eval (t:ℂ) = moment (Real.sqrt t) p := by
  simpa only [← Complex.ofReal_pow,Real.sq_sqrt ht] using poly_eval p (Real.sqrt t)

theorem poly_eq_iff (p q : P) : poly p = poly q ↔ ∀ a, moment a p = moment a q := by
  constructor
  · intro h a
    rw [← poly_eval,← poly_eval,h]
  · intro h
    exact square_ext fun a => by rw [poly_eval,poly_eval,h]

theorem poly_zero_iff (p : P) : poly p = 0 ↔ ∀ a, moment a p = 0 := by
  simpa only [map_zero] using poly_eq_iff p 0

theorem poly_one : poly 1 = 1 := square_ext fun _ => by rw [poly_eval,moment_one,eval_one]
theorem poly_lit (z : ℂ) : poly (lit z) = C z :=
  square_ext fun _ => by rw [poly_eval,moment_lit,eval_C]
theorem poly_D (Y : Vec R) (p : P) : poly (D Y p) = 0 :=
  (poly_zero_iff _).mpr fun a => moment_D a Y p
theorem poly_field (f : R) : poly (field f) = 0 :=
  (poly_zero_iff _).mpr fun a => moment_field a f
theorem poly_step (f : R) (p : P) : poly (field f * p) = X * poly (d f p) :=
  square_ext fun _ => by rw [poly_eval,moment_step,eval_mul,eval_X,poly_eval]

theorem poly_pair (f g : R) : poly (field f*field g) = X * C (B f g) := by
  rw [poly_step,d_field,poly_lit,B_symm]

theorem unit_B : B 1 1 = 1 := by rw [B,one_mul,avg_one,Complex.ofReal_one]
theorem poly_sq_unit : poly (field 1 ^ 2) = X := by
  rw [sq,poly_pair,unit_B,map_one,mul_one]

#print axioms poly_eval
#print axioms poly_sqrt
#print axioms poly_zero_iff
#print axioms poly_D
#print axioms poly_step
#print axioms poly_sq_unit
end ADM.Quantum.HalfFock.Variance
