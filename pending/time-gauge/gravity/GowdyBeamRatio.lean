import GowdyBeamInvariant

/-! # Elapsed area from the simultaneous high-pass and conserved charge readings -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum Operator.Spectrum.Occupation
open scoped Classical
variable {A a b h m L ε : ℝ}

def infer (u v : ℝ) := u/v

def misses (L ε u v : ℝ) := v ≤ 0 ∨ ε ≤ |infer u v-L|

theorem ratio_error (hh : 0 < h) (hL : 0 ≤ L) (hm : 0 < m) (he : 0 < ε)
    {u v : ℝ} (hb : misses L ε u v) :
    (ε*m)^2 ≤ ((h*u-L*m)^2 + (h*v-m)^2*(ε+L)^2)*2 := by
  have h0 : ε*m ≤ |h*u-L*m| + |h*v-m| * (ε+L) := by
    have ha := neg_le_abs (h*v-m)
    rcases hb with hv | hb
    · have hq : m ≤ |h*v-m| := by linarith [mul_nonpos_of_nonneg_of_nonpos hh.le hv]
      nlinarith only [mul_le_mul_of_nonneg_left hq he.le,
        mul_nonneg (abs_nonneg (h*v-m)) hL,abs_nonneg (h*u-L*m)]
    have hc : ε*|h*v| ≤ |h*u-L*(h*v)| := by
      by_cases hv : v = 0
      · simp [hv]; positivity
      have hu := mul_le_mul_of_nonneg_right hb (abs_nonneg (h*v))
      rw [← abs_mul,infer,show (u/v-L)*(h*v)=h*u-L*(h*v) by field_simp] at hu
      exact hu
    have hd : |h*u-L*(h*v)| ≤ |h*u-L*m| + L*|h*v-m| := by
      rw [show h*u-L*(h*v) = h*u-L*m-L*(h*v-m) by ring]
      exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_of_nonneg hL])
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (h*v)) he.le,
      mul_le_mul_of_nonneg_left ha he.le]
  refine (pow_le_pow_left₀ (by positivity) h0 2).trans ?_
  have ht := sq_nonneg (|h*u-L*m| - |h*v-m| * (ε+L))
  rw [sub_sq,mul_pow |h*v-m|,sq_abs,sq_abs] at ht
  rw [add_sq,mul_pow |h*v-m|,sq_abs,sq_abs]
  linarith


theorem ratio_bound {e : HilbertBasis Balanced ℂ (↥fixed)} {x : fixed} {f g : Balanced → ℝ}
    (hh : 0 < h) (hL : 0 ≤ L) (hm : 0 < m) (he : 0 < ε)
    (hf : Integrable (fun r => (h*r-L*m)^2) (Coordinates.law e f x))
    (hg : Integrable (fun r => (h*r-m)^2) (Coordinates.law e g x)) :
    ‖Coordinates.band e {z | misses L ε (f z) (g z)} x‖^2 ≤
      ((risk (Coordinates.law e f x) h (L*m) + risk (Coordinates.law e g x) h m * (ε+L)^2)*2) /
        (ε*m)^2 := by
  rw [le_div_iff₀ (by positivity : 0 < (ε*m)^2)]
  refine hasSum_le ?_ ((Coordinates.band_norm e _ x).mul_right ((ε*m)^2))
    (((risk_series hf).add ((risk_series hg).mul_right ((ε+L)^2))).mul_right 2)
  intro z
  by_cases hz : misses L ε (f z) (g z)
  · rw [Set.indicator_of_mem (show z ∈ {z | misses L ε (f z) (g z)} from hz)]
    apply (mul_le_mul_of_nonneg_left (ratio_error hh hL hm he hz) (prob_nonneg e x z)).trans
    exact le_of_eq (by ring)
  rw [Set.indicator_of_notMem (show z ∉ {z | misses L ε (f z) (g z)} from hz),zero_mul]
  have hp := prob_nonneg e x z
  positivity

#print axioms ratio_bound

end ADM.Gowdy.Beam
