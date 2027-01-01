import HalfMoments

/-! # Independent variance probes and their exact Gaussian cross terms -/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments
open TorusSpace Polynomial Variance
open scoped ComplexConjugate
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 245000
set_option maxHeartbeats 1100000

/-- A one-coordinate lift of a polynomial in the variance. -/
def probeAt (f : R) : ℂ[X] →ₗ[ℂ] P :=
  sequence fun n => (pairings n)⁻¹ • field f ^ (2*n)

theorem probeAt_power (f : R) (n : ℕ) :
    probeAt f (X^n) = (pairings n)⁻¹ • field f ^ (2*n) :=
  sequence_power _ n

private theorem conj_pairings (n : ℕ) : conj (pairings n) = pairings n := by
  induction n with
  | zero => rw [pairings,map_one]
  | succ n ih => rw [pairings,map_mul,map_add,map_natCast,map_one,ih]

private theorem adj_field_pow (f : R) (n : ℕ) : adj (field f ^ n) = field f ^ n := by
  induction n with
  | zero => rw [pow_zero,← lit_one,adj_lit,map_one]
  | succ n ih => rw [pow_succ,adj_mul,adj_field,ih]

theorem adj_probeAt (f : R) (p : ℂ[X]) :
    adj (probeAt f p) = probeAt f (p.map (starRingEnd ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.map_add,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,Polynomial.map_smul,
      Polynomial.map_pow,map_X,map_smul (probeAt f),map_smul (probeAt f),probeAt_power,
      map_smulₛₗ,map_smulₛₗ,
      map_inv₀,conj_pairings,adj_field_pow]

variable {f g : R} {p : P}

theorem poly_power_mul (hf : B f f = 1) (hp : d f p = 0) (n : ℕ) :
    poly (field f ^ (2*n) * p) = pairings n • ((X : ℂ[X])^n * poly p) := by
  induction n with
  | zero => rw [Nat.mul_zero,pow_zero,one_mul,pow_zero,one_mul,pairings,one_smul]
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ' _ (2*n+1),mul_assoc,poly_step,d_mul,hp,mul_zero,add_zero,
      power _ (d_mul f),d_field,hf,lit_one,one_mul,smul_mul_assoc,map_smul,ih,
      mul_smul_comm,mul_smul_comm,smul_smul,pairings,pow_succ',mul_assoc]

theorem poly_power_at (hf : B f f = 1) (n : ℕ) :
    poly (field f ^ (2*n)) = pairings n • (X : ℂ[X])^n := by
  simpa only [mul_one,poly_one] using poly_power_mul hf (d_one f) n

theorem poly_probe_mul (hf : B f f = 1) (hp : d f p = 0) (q : ℂ[X]) :
    poly (probeAt f q * p) = q * poly p := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add,add_mul,map_add,hq,hr,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,map_smul,probeAt_power,
      smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,poly_power_mul hf hp,
      inv_smul_smul₀ (pairings_ne n),smul_mul_assoc]

theorem poly_probe (hf : B f f = 1) (q : ℂ[X]) : poly (probeAt f q) = q := by
  simpa only [mul_one,poly_one] using poly_probe_mul hf (d_one f) q

private theorem d_power_orth (h : B f g = 0) (n : ℕ) : d f (field g ^ n) = 0 := by
  cases n with
  | zero => rw [pow_zero,d_one]
  | succ n =>
    rw [power _ (d_mul f),d_field,B_symm,h,lit_mul,zero_smul,smul_zero]

theorem d_probe_orth (h : B f g = 0) (q : ℂ[X]) : d f (probeAt g q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add,map_add,hq,hr,add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,map_smul,probeAt_power,
      map_smul,map_smul,d_power_orth h,smul_zero,smul_zero]

theorem poly_independent (hf : B f f = 1) (hg : B g g = 1) (h : B f g = 0)
    (p q : ℂ[X]) : poly (probeAt f p * probeAt g q) = p * q := by
  rw [poly_probe_mul hf (d_probe_orth h q),poly_probe hg]

theorem poly_diagonal (hf : B f f = 1) (p q : ℂ[X]) :
    poly (probeAt f p * probeAt f q) = poly (unitLift p * unitLift q) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    rw [map_add,add_mul,map_add,hr,hs,map_add,add_mul,map_add]
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add r s hr hs =>
      rw [map_add,mul_add,map_add,hr,hs,map_add,mul_add,map_add]
    | monomial m b =>
      simp only [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,map_smul,probeAt_power,
        unitLift_power,smul_mul_assoc,mul_smul_comm,← pow_add,← Nat.left_distrib,
        poly_power_at hf,poly_even]

#print axioms adj_probeAt
#print axioms poly_power_mul
#print axioms poly_independent
#print axioms poly_diagonal
end ADM.Quantum.HalfFock.Moments
