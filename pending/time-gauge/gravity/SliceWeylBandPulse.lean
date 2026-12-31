import SliceWeylBandGram

/-! # The imaginary part of the measured two-point function. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Recoil
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm lineFreq)
open Scalar (omega sincTime)
open Smear (Profile)
open Slot
open Fock (Mode)
open scoped InnerProduct Real
variable {δ ε t r x y : ℝ} {p : Profile δ} {q : Profile ε} {k : Momentum}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

theorem rate_ge (n : ℤ) : 1 ≤ rate n := by
  nlinarith [rate_sq n,rate_pos n,sq_nonneg (n:ℝ)]

theorem rate_neg (n : ℤ) : rate (-n) = rate n := by simp [rate,lineFreq]

theorem ray_sum (p : Profile δ) (W : ℤ → ℝ) (x : ℝ) :
    Summable (ray p W x) := by
  refine Summable.of_norm_bounded p.summable fun n => ?_
  rw [ray,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (p.nonneg n) (rate_pos n).le)]
  exact div_le_self (p.nonneg n) (rate_ge n)

def pulse (p : Profile δ) (W : ℤ → ℝ) (x : ℝ) :=
  ∑' n : ℤ, p.a n * Real.cos (n*x) * (Real.sin (W n) / rate n)

theorem ray_im (p : Profile δ) {W : ℤ → ℝ} (he : ∀ n, W (-n) = W n) (x : ℝ) :
    (∑' n : ℤ, ray p W x n).im = pulse p W x := by
  have hs := Complex.hasSum_im (ray_sum p W x).hasSum
  have h := (hs.add ((Equiv.neg ℤ).hasSum_iff.mpr hs)).mul_left (1/2:ℝ)
  rw [show ∀ a : ℝ, 1/2*(a+a) = a by intro; ring] at h
  refine (HasSum.tsum_eq (f:=fun n : ℤ => p.a n * Real.cos (n*x) * (Real.sin (W n) / rate n))
    (h.congr_fun ?_)).symm
  intro n
  simp only [Function.comp_apply,Equiv.neg_apply,ray,phase,Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im,he,p.even,rate_neg,Int.cast_neg,neg_mul,Real.sin_add,
    Real.cos_neg,Real.sin_neg]
  ring
#print axioms rate_ge
#print axioms rate_neg
#print axioms ray_sum
#print axioms ray_im

end Tidal.Recoil

end ADM.Slice
