import LieCompressPositive
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # An explicit finite isometric dilation of the perturbed tracial channel -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open scoped Kronecker

variable {I E J ι : Type}

def factor (G : Matrix J (I × E) ℂ) : Matrix (I × J) E ℂ :=
  Matrix.of fun u i => G u.2 (u.1,i)

def amp (J : Type) [DecidableEq J] (A : Mat I) : Mat (I × J) := A ⊗ₖ (1 : Mat J)

def compress [Fintype I] (V : Matrix I E ℂ) (A : Mat I) := Vᴴ * A * V

theorem compress_sub [Fintype I] (V : Matrix I E ℂ) (A B : Mat I) :
    compress V (A-B) = compress V A - compress V B := by
  rw [compress,Matrix.mul_sub,Matrix.sub_mul,compress,compress]

theorem compress_scale [Fintype I] (V : Matrix I E ℂ) (A : Mat I) (r : ℝ) :
    compress V (r • A) = r • compress V A := by
  rw [compress,Matrix.mul_smul,Matrix.smul_mul,compress]

theorem amp_hermitian (J : Type) [DecidableEq J] {A : Mat I} (hA : A.IsHermitian) :
    (amp J A).IsHermitian := by
  rw [IsHermitian,amp,conjTranspose_kronecker,hA.eq,conjTranspose_one]

theorem amp_word (J : Type) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (A : ι → Mat I) (w : List ι) :
    word (fun i => amp J (A i)) w = amp J (word A w) := by
  induction w with
  | nil => rw [word,word,amp,one_kronecker_one]
  | cons i w ih =>
    rw [word,word,ih,amp,amp,amp,← mul_kronecker_mul,one_mul]

theorem compress_factor [Fintype I] [Fintype J] [DecidableEq J]
    (G : Matrix J (I × E) ℂ) (A : Mat I) :
    compress (factor G) (amp J A) = read A (Gᴴ * G) := by
  ext i j
  rw [compress,Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,factor,of_apply,
    amp,kronecker_apply,Matrix.one_apply,mul_ite,ite_mul,zero_mul,mul_zero,mul_one,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,read]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def average [Fintype I] (E : Type) [DecidableEq E] (A : Mat I) :=
  mass I • (A.trace • (1 : Mat E))

theorem average_one (I E : Type) [Fintype I] [DecidableEq I] [Nonempty I] [DecidableEq E] :
    average E (1 : Mat I) = 1 := by
  have hn : (Fintype.card I:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext i j
  rw [average,trace_one,mass,smul_apply,smul_apply,Complex.real_smul,smul_eq_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem read_gram [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq E]
    {G : Matrix J (I × E) ℂ} {R : Mat (I × E)}
    (hG : Gᴴ * G = mass I • (1 : Mat (I × E)) + R) (A : Mat I) :
    compress (factor G) (amp J A) = average E A + read A R := by
  rw [compress_factor,hG,read_add,read_scale,read_one,average]

#print axioms factor
#print axioms amp
#print axioms compress
#print axioms compress_sub
#print axioms compress_scale
#print axioms amp_hermitian
#print axioms amp_word
#print axioms compress_factor
#print axioms average
#print axioms average_one
#print axioms read_gram
end ADM.Quantum.LieCompress
