import HalfUnitaryTilt
import HalfUnitaryDerivative

/-! # Exponential vector kernels with polynomial insertions -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000

def single (g : R) (w : ℂ) : Moment :=
  (innerSL ℂ (embed 1)).toLinearMap.comp (wave g w)

def kernel (f : R) (z : ℂ) (g : R) (w : ℂ) : Moment :=
  (innerSL ℂ (wave f z 1)).toLinearMap.comp (wave g w)

variable (f : R) (z : ℂ) (g : R) (w : ℂ) (p q : P)

theorem single_apply : single g w q = ⟪embed 1,wave g w q⟫_ℂ := rfl
theorem kernel_apply : kernel f z g w q = ⟪wave f z 1,wave g w q⟫_ℂ := rfl

theorem single_series : Series expect (single g w) g w := by
  intro r
  refine ((wave_sum g w r).mapL (innerSL ℂ (embed 1))).congr_fun fun n => ?_
  have e : adj 1 = 1 := by simpa only [map_one,lit_one] using adj_lit 1
  rw [innerSL_apply,term,inner_smul_right,embed_inner,form_apply,e,one_mul]

theorem single_tilt : Tilt (single g w) (fun a => w * B g a) := by
  simpa only [zero_add] using tilt_base.expand (single_series g w)

theorem embed_wave :
    ⟪embed p, wave g w q⟫_ℂ = single g w (adj p*q) := by
  refine ((wave_sum g w q).mapL (innerSL ℂ (embed p))).unique ?_
  refine (single_series g w (adj p*q)).congr_fun fun n => ?_
  rw [innerSL_apply,term,inner_smul_right,embed_inner,form_apply,mul_left_comm]

theorem conj_coefficient (n : ℕ) : conj (coefficient z n) = coefficient (conj z) n := by
  simp [coefficient]

theorem wave_left_sum (y : Space) :
    HasSum (fun n => coefficient (conj z) n * ⟪embed (field f ^ n * p), y⟫_ℂ)
      ⟪wave f z p,y⟫_ℂ := by
  have h := Complex.hasSum_conj'.mpr ((wave_sum f z p).mapL (innerSL ℂ y))
  simpa only [innerSL_apply,inner_conj_symm,term,inner_smul_left,conj_coefficient] using h

theorem kernel_series : Series (single g w) (kernel f z g w) f (conj z) := by
  intro r
  refine (wave_left_sum f z 1 (wave g w r)).congr_fun fun n => ?_
  rw [mul_one,embed_wave,adj_pow,adj_field]

theorem kernel_tilt : Tilt (kernel f z g w) (fun a => w * B g a + conj z * B f a) :=
  (single_tilt g w).expand (kernel_series f z g w)

theorem wave_inner :
    ⟪wave f z p,wave g w q⟫_ℂ = kernel f z g w (adj p*q) := by
  refine (wave_left_sum f z p (wave g w q)).unique ?_
  refine (kernel_series f z g w (adj p*q)).congr_fun fun n => ?_
  rw [embed_wave,adj_mul,adj_pow,adj_field,mul_assoc]

theorem kernel_field (a : R) :
    kernel f z g w (field a) = (w * B g a + conj z * B f a) * kernel f z g w 1 := by
  simpa only [mul_one,d_one,map_zero,zero_add] using kernel_tilt f z g w a 1

#print axioms kernel_tilt
#print axioms wave_inner
#print axioms kernel_field
end ADM.Quantum.HalfFock
