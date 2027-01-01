import LieCompressBlocks
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Uniform control of the actual exponential on the fixed low subspace -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open scoped Matrix.Norms.L2Operator
open NormedSpace (exp)

variable {I J E H : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype H]

theorem gram_norm [DecidableEq E] {A : Matrix I E ℂ} {B : Matrix J E ℂ} (h : Aᴴ*A = Bᴴ*B) :
    ‖A‖ = ‖B‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq,sq,← l2_opNorm_conjTranspose_mul_self,← l2_opNorm_conjTranspose_mul_self,h]

theorem isometry_norm [DecidableEq E] {A : Matrix I E ℂ} (h : Aᴴ*A = 1) :
    ‖A‖ ≤ 1 := by
  have h₁ := l2_opNorm_conjTranspose_mul_self (1 : Mat E)
  rw [conjTranspose_one,Matrix.one_mul] at h₁
  have h₂ := l2_opNorm_conjTranspose_mul_self A
  rw [h] at h₂
  nlinarith only [h₁,h₂,sq_nonneg (‖(1:Mat E)‖-1),sq_nonneg (‖A‖-1)]

theorem isometry_mul_norm [DecidableEq E] [DecidableEq I] {A : Matrix J I ℂ} (h : Aᴴ*A = 1)
    (X : Matrix I E ℂ) : ‖A * X‖ = ‖X‖ := by
  apply gram_norm
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ Aᴴ A,h,Matrix.mul_one]

variable [DecidableEq E] [DecidableEq H] {S : Mat (E ⊕ H)} {V : Matrix H E ℂ} {c e : ℝ}

def flow [DecidableEq I] (B : Mat I) (t : ℝ) :=
  exp ℂ (((t:ℂ)*Complex.I) • B)

theorem flow_unitary [DecidableEq I] {B : Mat I} (hB : B.IsHermitian) (t : ℝ) :
    flow B t ∈ unitary (Mat I) := by
  have hu : (t:ℂ)*Complex.I ∈ skewAdjoint ℂ := by
    rw [skewAdjoint.mem_iff,StarMul.star_mul,Complex.star_def,
      Complex.conj_I,Complex.conj_ofReal,neg_mul,mul_comm]
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ℂ
    (IsSelfAdjoint.smul_mem_skewAdjoint hu (show IsSelfAdjoint B from hB))

theorem flow_blend (hs : S*S = 1) (B : Mat E) (A : Mat H) (t : ℝ) :
    flow (blend S B A) t = blend S (flow B t) (flow A t) := by
  have h : Continuous (factory hs) := by
    change Continuous (fun p : Mat E × Mat H => S * fromBlocks p.1 0 0 p.2 * S)
    exact (continuous_const.matrix_mul (continuous_fst.matrix_fromBlocks continuous_const
      continuous_const continuous_snd)).matrix_mul continuous_const
  let z := (t:ℂ)*Complex.I
  have ht := NormedSpace.map_exp ℂ (factory hs) h (z • B,z • A)
  change blend S _ _ = exp ℂ (blend S (z • B) (z • A)) at ht
  rw [Prod.fst_exp,Prod.snd_exp,blend_smul] at ht
  exact ht.symm

/-- The error includes leakage into the high block. It is bounded for
all real times, without using any bound on the hidden generator norms. -/
theorem blend_bound (hS : S.IsHermitian) (hs : S*S = 1)
    (h : S * low E H = mix V c e) (hV : Vᴴ * V = 1) (he : 0 < e)
    {B : Mat E} {A : Mat H} (hb : Bᴴ * B = 1) (ha : Aᴴ * A = 1) :
    ‖blend S B A * low E H - low E H * B‖ ≤ 2*e := by
  have hU : Sᴴ*S = 1 := by rw [hS.eq,hs]
  let D := A * V - V * B
  have hD : ‖D‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [isometry_mul_norm ha,isometry_mul_norm hV]
    linarith only [isometry_norm hV,isometry_norm hb]
  have hdiff : S * (blend S B A * low E H - low E H * B) =
      stack (0 : Mat E) ((e:ℂ) • D) := by
    rw [blend,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,hs,Matrix.one_mul,Matrix.mul_assoc,h,← Matrix.mul_assoc,h,
      mix,block_stack,stack_mul]
    ext (i|i) j
    · simp [stack,Matrix.mul_smul,Matrix.smul_mul]
    · simp only [stack,of_apply,Sum.elim_inr,Matrix.mul_smul,Matrix.smul_mul,
        sub_apply,smul_apply,Complex.real_smul,D,smul_eq_mul,mul_sub]
  rw [← isometry_mul_norm hU,hdiff]
  have hk : ‖stack (0 : Mat E) ((e:ℂ) • D)‖ = ‖(e:ℂ) • D‖ := by
    apply gram_norm
    rw [stack_gram,Matrix.mul_zero,zero_add]
  rw [hk,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,mul_comm]
  exact mul_le_mul_of_nonneg_right hD he.le

theorem flow_bound (hS : S.IsHermitian) (hs : S*S = 1)
    (h : S * low E H = mix V c e) (hV : Vᴴ * V = 1) (he : 0 < e)
    {B : Mat E} {A : Mat H} (hB : B.IsHermitian) (hA : A.IsHermitian) (t : ℝ) :
    ‖flow (blend S B A) t * low E H - low E H * flow B t‖ ≤ 2*e := by
  rw [flow_blend hs]
  exact blend_bound hS hs h hV he (unitary.mem_iff.mp (flow_unitary hB t)).1
    (unitary.mem_iff.mp (flow_unitary hA t)).1

#print axioms blend_bound
#print axioms gram_norm
#print axioms isometry_norm
#print axioms isometry_mul_norm
#print axioms flow
#print axioms flow_unitary
#print axioms flow_blend
#print axioms flow_bound
end ADM.Quantum.LieCompress
