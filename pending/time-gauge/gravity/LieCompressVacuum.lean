import LieCompressInterior

/-! # Amplification by the test space and compression to oscillator level zero -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open scoped Kronecker

variable {J ι : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem amp_mul (E : Type) [Fintype E] [DecidableEq E] (M N : Mat J) :
    amp E (M*N) = amp E M * amp E N := by
  rw [amp,amp,amp,← mul_kronecker_mul,one_mul]

omit [Fintype J] [DecidableEq J] in
theorem amp_sub (E : Type) [DecidableEq E] (M N : Mat J) :
    amp E (M-N) = amp E M - amp E N := by
  ext i j
  simp [amp,sub_mul]

omit [DecidableEq J] in
theorem amp_eval (E : Type) [Fintype E] [DecidableEq E] (A : ι → Mat J) (q : Bracket ι) :
    q.eval (fun i => amp E (A i)) = amp E (q.eval A) := by
  induction q with
  | gen i => rfl
  | comm x y hx hy =>
    rw [Bracket.eval,hx,hy,Bracket.eval,amp_sub,amp_mul,amp_mul]

omit [DecidableEq J] in
theorem scale_eval (r : ℝ) (A : ι → Mat J) (q : Bracket ι) :
    q.eval (fun i => r • A i) = (r^q.degree) • q.eval A := by
  induction q with
  | gen i => simp [Bracket.eval,Bracket.degree]
  | comm x y hx hy =>
    rw [Bracket.eval,hx,hy,Bracket.eval,Bracket.degree,pow_add,smul_sub,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,smul_smul,smul_smul,
      mul_comm (r^y.degree) (r^x.degree)]

namespace Oscillator

variable {d : ℕ}

def vacuum (E : Type) [DecidableEq E] (d : ℕ) : Matrix (Level d × E) E ℂ :=
  Matrix.of fun u j => if u = (0,j) then 1 else 0

theorem vacuum_iso (E : Type) [Fintype E] [DecidableEq E] (d : ℕ) :
    (vacuum E d)ᴴ * vacuum E d = 1 := by
  ext i j
  simp [vacuum,Matrix.mul_apply,Matrix.one_apply,eq_comm]

theorem vacuum_entry (E : Type) [Fintype E] [DecidableEq E] (M : Mat (Level d)) :
    compress (vacuum E d) (amp E M) = M 0 0 • (1 : Mat E) := by
  ext i j
  simp [compress,vacuum,Matrix.mul_apply,amp]

def block (E : Type) [DecidableEq E] (d : ℕ) (e : ℝ) (a : Bool) :=
  e⁻¹ • amp E (quad d a)

theorem block_hermitian (E : Type) [DecidableEq E] (d : ℕ) (e : ℝ) (a : Bool) :
    (block E d e a).IsHermitian := by
  rw [IsHermitian,block,conjTranspose_smul,star_trivial,(amp_hermitian _ (quad_hermitian _ _)).eq]

theorem block_bracket (E : Type) [Fintype E] [DecidableEq E] {e : ℝ} (he : 0 < e)
    (q : Bracket Bool) (hq : q.degree ≤ d) :
    (e^2) • compress (vacuum E d) (q.eval (block E d e)) = signal q • (1 : Mat E) := by
  unfold block
  rw [scale_eval,amp_eval,compress_scale,vacuum_entry,vacuum_bracket q hq]
  by_cases h : q.degree = 2
  · rw [h,smul_smul,← mul_pow,mul_inv_cancel₀ he.ne',one_pow,one_smul]
  rw [signal,canonical_other _ h,Matrix.zero_apply,zero_smul,smul_zero,smul_zero]

theorem block_pair (E : Type) [Fintype E] [DecidableEq E] {e : ℝ} (he : 0 < e)
    (a b : Bool) (hd : 0 < d) :
    (e^2) • compress (vacuum E d) (block E d e a * block E d e b) =
      covariance a b • (1 : Mat E) := by
  rw [block,block,Matrix.smul_mul,Matrix.mul_smul,← amp_mul,compress_scale,compress_scale,
    vacuum_entry,vacuum_pair a b hd,smul_smul e⁻¹,← sq,smul_smul (e^2),← mul_pow,
    mul_inv_cancel₀ he.ne',one_pow,one_smul]

#print axioms amp_mul
#print axioms amp_sub
#print axioms amp_eval
#print axioms scale_eval
#print axioms vacuum
#print axioms vacuum_iso
#print axioms vacuum_entry
#print axioms block
#print axioms block_hermitian
#print axioms block_bracket
#print axioms block_pair
end Oscillator
end ADM.Quantum.LieCompress
