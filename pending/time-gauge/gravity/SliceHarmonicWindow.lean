import SliceHarmonicEstimate
import SliceHarmonicWeight

/-! # Quantitative return on every band of positive width -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence.Harmonic
open Complex
variable {a b L E C τ : ℝ} {z : ℂ} {F : ℂ → ℂ}

/-- Inverse of the inward normal derivative of the harmonic measure at zero. -/
def cost (a b : ℝ) : ℝ := 1 / (2/Real.pi*(1/a-1/b))

theorem slope_pos (ha : 0 < a) (hab : a < b) : 0 < 2/Real.pi*(1/a-1/b) :=
  mul_pos (by positivity) (sub_pos.mpr (one_div_lt_one_div_of_lt ha hab))

theorem cost_pos (ha : 0 < a) (hab : a < b) : 0 < cost a b :=
  one_div_pos.mpr (slope_pos ha hab)

theorem estimate (ha : 0 < a) (hab : a < b) : Estimate a b (cost a b) :=
  of_deriv (fun _ hz hr => W_le ha hab hz hr) (fun _ ht => W_outside ha hab ht)
    (slope_pos ha hab) (W_zero ha hab) (W_deriv ha hab)

theorem cost_clock {d T : ℝ} (hd : 0 < d) (hT : 4*d < T) :
    cost (2*d) (T/2) = Real.pi*d*T / (T-4*d) := by
  have ht : 0 < T := by linarith
  have hp := Real.pi_pos
  have hc : 0 < T-4*d := by linarith
  have hr := slope_pos (a := 2*d) (b := T/2) (by positivity) (by linarith)
  rw [cost,div_eq_iff hr.ne']
  rw [div_mul_eq_mul_div,eq_div_iff hc.ne']
  field_simp
  ring

#print axioms slope_pos
#print axioms cost_pos
#print axioms estimate
#print axioms cost_clock

end Confidence.Harmonic

end ADM.Slice
