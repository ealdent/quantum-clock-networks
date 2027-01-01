import HalfDilationAlgebra
import GowdyWeylStrong
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # The exponential variance law in log coordinates
Under t = exp x, the weight exp(−t) dt has log-density exp(x−exp x).
Taking its square root puts every polynomial into ordinary L²(dx).
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter Polynomial
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 230000

abbrev H := Lp ℂ 2 (volume : Measure ℝ)

section Change
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exp_integrable (g : ℝ → E) :
    IntegrableOn g (Ioi 0) ↔ Integrable (fun x : ℝ => Real.exp x • g (Real.exp x)) := by
  simpa only [image_univ,Real.range_exp,abs_of_pos (Real.exp_pos _),integrableOn_univ]
    using integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g

theorem exp_integral (g : ℝ → E) :
    (∫ t in Ioi 0, g t) = ∫ x : ℝ, Real.exp x • g (Real.exp x) := by
  simpa only [image_univ,Real.range_exp,abs_of_pos (Real.exp_pos _),Measure.restrict_univ]
    using integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g
end Change

def amp (c x : ℝ) : ℝ := Real.exp ((x-c*Real.exp x)/2)
def weight (x : ℝ) := amp 1 x
def basis (c : ℝ) (n : ℕ) (x : ℝ) : ℝ := amp c x * Real.exp x ^ n

theorem amp_pos (c x : ℝ) : 0 < amp c x := Real.exp_pos _
theorem basis_pos (c : ℝ) (n : ℕ) (x : ℝ) : 0 < basis c n x :=
  mul_pos (amp_pos _ _) (pow_pos (Real.exp_pos _) _)

theorem amp_square (c x : ℝ) : amp c x ^ 2 = Real.exp x * Real.exp (-c * Real.exp x) := by
  rw [amp,sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem basis_square (c : ℝ) (n : ℕ) (x : ℝ) :
    basis c n x ^ 2 = Real.exp x * (Real.exp x ^ (2*n) * Real.exp (-c * Real.exp x)) := by
  rw [basis,mul_pow,amp_square,two_mul,pow_add]
  ring

theorem basis_mem {c : ℝ} (hc : 0 < c) (n : ℕ) : MemLp (basis c n) 2 volume := by
  have he : Continuous (basis c n) := by unfold basis amp; fun_prop
  apply (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mpr
  have ht : IntegrableOn (fun t : ℝ => t^(2*n) * Real.exp (-c*t)) (Ioi 0) := by
    simpa only [Real.rpow_one,Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s:=((2*n:ℕ):ℝ))
        (by linarith [Nat.cast_nonneg (α:=ℝ) (2*n)]) (le_refl 1) hc
  simpa only [Real.norm_eq_abs,sq_abs,basis_square,smul_eq_mul]
    using (exp_integrable _).mp ht

def raw (p : ℂ[X]) (x : ℝ) : ℂ := weight x * p.eval (Real.exp x : ℂ)

theorem raw_const (z : ℂ) (x : ℝ) : raw (C z) x = weight x * z := by
  rw [raw,eval_C]

theorem raw_pow (n : ℕ) (x : ℝ) : raw (X^n) x = (basis 1 n x:ℂ) := by
  rw [raw,eval_pow,eval_X,basis,Complex.ofReal_mul,Complex.ofReal_pow,weight]

theorem raw_add (p q : ℂ[X]) (x : ℝ) : raw (p+q) x = raw p x + raw q x := by
  rw [raw,raw,raw,eval_add,mul_add]

theorem raw_smul (c : ℂ) (p : ℂ[X]) (x : ℝ) : raw (c • p) x = c • raw p x := by
  rw [raw,raw,eval_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem raw_continuous (p : ℂ[X]) : Continuous (raw p) := by
  unfold raw weight amp
  exact (by fun_prop : Continuous (fun x : ℝ =>
    (Real.exp ((x-1*Real.exp x)/2) : ℂ))).mul
    (p.continuous.comp (Complex.continuous_ofReal.comp Real.continuous_exp))

theorem raw_mem (p : ℂ[X]) : MemLp (raw p) 2 volume := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : raw (p+q) = raw p + raw q := funext (raw_add p q)
    rw [e]
    exact hp.add hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,C_mul']
    have e : raw (c • (X^n : ℂ[X])) = c • raw (X^n) := funext (raw_smul _ _)
    rw [e]
    apply MemLp.const_smul
    refine (basis_mem zero_lt_one n).of_le (raw_continuous _).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by rw [raw_pow,Complex.norm_real]

def J : ℂ[X] →ₗ[ℂ] H where
  toFun p := (raw_mem p).toLp _
  map_add' p q := by
    apply Lp.ext
    filter_upwards [(raw_mem (p+q)).coeFn_toLp,Lp.coeFn_add ((raw_mem p).toLp _)
      ((raw_mem q).toLp _),(raw_mem p).coeFn_toLp,(raw_mem q).coeFn_toLp] with x e h a b
    rw [e,h,Pi.add_apply,a,b,raw_add]
  map_smul' z p := by
    apply Lp.ext
    filter_upwards [(raw_mem (z • p)).coeFn_toLp,Lp.coeFn_smul z
      ((raw_mem p).toLp _),(raw_mem p).coeFn_toLp] with x e h a
    simp only [e,h,Pi.smul_apply,a,raw_smul,RingHom.id_apply]

theorem J_ae (p : ℂ[X]) : ⇑(J p) =ᵐ[volume] raw p := (raw_mem p).coeFn_toLp

theorem J_inner (p q : ℂ[X]) :
    ⟪J p,J q⟫_ℂ = ∫ t : ℝ in Ioi 0, (Real.exp (-t):ℂ) * conj (p.eval (t:ℂ)) * q.eval (t:ℂ) := by
  rw [L2.inner_def,exp_integral]
  apply integral_congr_ae
  filter_upwards [J_ae p,J_ae q] with x hp hq
  rw [hp,hq,RCLike.inner_apply,raw,raw,map_mul,Complex.conj_ofReal,Complex.real_smul]
  have e : (weight x : ℂ)^2 = (Real.exp x : ℂ) * Real.exp (-Real.exp x) := by
    rw [← Complex.ofReal_pow,weight,amp_square,neg_one_mul,Complex.ofReal_mul]
  calc
    _ = (weight x:ℂ)^2 * conj (p.eval (Real.exp x:ℂ)) * q.eval (Real.exp x:ℂ) := by ring
    _ = _ := by rw [e]; ring

theorem J_unit : ‖J 1‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),J_inner]
  simp only [eval_one,map_one,mul_one,integral_complex_ofReal,integral_exp_neg_Ioi_zero]
  norm_num

#print axioms basis_mem
#print axioms raw_mem
#print axioms J_ae
#print axioms J_inner
#print axioms J_unit
end ADM.Quantum.HalfFock.Dilation
