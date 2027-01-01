import SliceWeylBandPulse

/-! # The slab in the kinematic graviton dynamics. -/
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

theorem free_zero (p : Profile δ) (h : δ + |t| / 2 < |Real.sin (x/2)|) :
    pulse p (fun n => rate n*t) x = 0 := by
  have hs := Complex.hasSum_re (Scalar.causal_line (a:=fun n => (p.a n:ℂ))
    (Complex.summable_ofReal.mpr p.summable) p.vanish (by norm_num : (0:ℝ) ≤ 2) h)
  change ∑' n : ℤ, p.a n * Real.cos (n*x) * (Real.sin (rate n*t) / rate n) = 0
  rw [Complex.zero_re] at hs
  apply HasSum.tsum_eq
  refine hs.congr_fun (fun n => ?_)
  change _ = ((p.a n:ℂ) * phase (n*x) * (sincTime (rate n) t:ℂ)).re
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.re_ofReal_mul,phase,Complex.exp_ofReal_mul_I_re,sincTime,if_neg (rate_pos n).ne']

theorem free_im (p : Profile δ) (q : Profile ε) (r t x y : ℝ) :
    (∑' m, conj (slab p r x m) * slab q t y m).im =
      gain (p.combine q) * pulse (p.combine q) (fun n => rate n*(t-r)) (x-y) := by
  have h := atom_total p q r t x y (fun _ => 0) (fun n => rate n*(t-r)) (by simp)
  simp only [atom,show phase 0 = 1 by simp [phase],mul_one] at h
  rw [h,Complex.im_ofReal_mul,ray_im _ (by simp [rate_neg])]

def detector (p : Profile δ) (t x : ℝ) :=
  Fock.payloadField (slab p t x) (slab_sum p t x) (slab_zero p t x)

/-- Transport only the free payload. This is the full operator identity
on the common dense domain, with no vacuum or state assumptions. -/
theorem free_commute (p : Profile δ) (q : Profile ε)
    (h : δ + ε + |t-r| / 2 < |Real.sin ((x-y)/2)|) :
    Commute (detector p r x) (detector q t y) := by
  have hz : (∑' m, conj (slab p r x m) * slab q t y m).im = 0 := by
    rw [free_im,free_zero _ h,mul_zero]
  have hS := Fock.skew_sum (slab_sum p r x) (slab_sum q t y)
  rw [sub_eq_zero.mpr (show (∑' m, conj (slab p r x m) * slab q t y m) =
       conj (∑' m, conj (slab p r x m) * slab q t y m) by
         apply Complex.ext <;> simp [hz])] at hS
  refine LinearMap.ext (fun v => ?_)
  have hh := Fock.payload_comm_apply (slab_sum p r x) (slab_sum q t y) (slab_zero p r x) (slab_zero q t y) hS v
  rw [zero_smul] at hh
  exact sub_eq_zero.mp hh
#print axioms free_zero
#print axioms free_im
#print axioms free_commute

end Tidal.Recoil

end ADM.Slice
