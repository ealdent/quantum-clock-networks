import GowdyWeylFourier
import SliceShiftBase
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The strong derivative of frequency modulation has the classical multiplier

We take representatives only along one countable sequence of difference
quotients. No pointwise regularity of an L² orbit is postulated.
-/
noncomputable section
namespace ADM.Slice.Hardy
open Filter MeasureTheory Gowdy.Weyl
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

variable {x w : Shift.H}

theorem phase_rate (r : ℝ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => phase (-t * r) * z) (-Complex.I * r * z) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).neg.mul_const r).ofReal_comp.mul_const
    Complex.I).cexp.mul_const z
  simpa only [Pi.neg_apply,phase,neg_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul,
    neg_mul,Complex.ofReal_neg, mul_comm (r:ℂ) Complex.I] using h

theorem modulation_ae (hd : HasDerivAt (fun s : ℝ => W 0 (-s) x) w 0) :
    ∀ᵐ r : ℝ ∂volume, w r = -Complex.I * r * x r := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  simp only [zero_add, neg_zero, W_zero] at hd
  obtain ⟨t,ht,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hd).exists_seq_tendsto_ae'
  have hquot (s : ℝ) :
      ∀ᵐ r : ℝ ∂volume, (s⁻¹ • (W 0 (-s) x - x)) r =
        s⁻¹ • (phase (-s * r) * x r - x r) := by
    filter_upwards [Lp.coeFn_smul s⁻¹ (W 0 (-s) x - x), Lp.coeFn_sub (W 0 (-s) x) x,
      W_ae 0 (-s) x] with r hr hs hx
    rw [hr,Pi.smul_apply,hs,Pi.sub_apply,hx,action,zero_div,sub_zero]
  filter_upwards [hlim,ae_all_iff.mpr fun n => hquot (t n)] with r hr hn
  have hp := hasDerivAt_iff_tendsto_slope_zero.mp (phase_rate r (x r))
  simp only [zero_add,neg_zero,zero_mul,phase_zero,one_mul] at hp
  exact tendsto_nhds_unique hr ((hp.comp ht).congr' (Eventually.of_forall fun n => (hn n).symm))

#print axioms phase_rate
#print axioms modulation_ae
end ADM.Slice.Hardy
