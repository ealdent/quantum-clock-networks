import WickScaleProtocol

/-!
A finite-iteration error bar for signed Hubble recovery. The only condition
on the two stored vacuum probabilities is correct branch selection. The
third error is measured against the correctly aligned interference effect.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Flow Flow.DeSitter Flow.DeSitter.Torus
open Filter Set Wick
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
variable {c d s t u v : ℝ} {f p : ℝ → ℂ}

theorem standard_abs (R : ℝ) : |hubble (standard R)| = 1 := by
  unfold standard hubble
  split <;> norm_num

namespace Protocol
variable {g : Triad} (P : Protocol g) (e : Catalog)

/-- A finite number of scalar calibration steps, no further experiments. -/
def estimateH (M : ℝ) (w : Sample) (n : ℕ) : ℝ :=
  let R := freeRate e w.1
  hubble (standard R) * P.solve e R (P.projectSample e w) n / P.coupling e M

theorem estimateH_bound {M : ℝ} (hc : c ≠ 0) (hM : |hubble c| ≤ M)
    (h : History s t (P.applied e c)) (w : Sample) (n : ℕ)
    (hs : standard (freeRate e w.1) = standard (DeSitter.rate c t)) :
    |P.estimateH e M w n - hubble c| ≤
      ((1/2:ℝ)^n * P.cutoff e +
        2 * (|w.2 - (P.experiment e M hc h).2| / ‖P.slopeAt (DeSitter.rate c t)‖)) /
      P.coupling e M := by
  let R := freeRate e w.1
  let d := standard R
  let α := P.coupling e M
  let x := |hubble c| * α
  let b := P.projectSample e w
  let z := P.experiment e M hc h
  have hx : |x| ≤ P.cutoff e := P.inside e (by rw [abs_abs]; exact hM)
  have hd : d = standard (hubble c) := hs.trans (standard_rate c t)
  have hc' : hubble c = hubble d * x / α := by
    unfold x
    rw [← mul_assoc, mul_div_cancel_right₀ _ (P.coupling_pos e M).ne', ← ratio_standard, ← hd]
    have hne : d ≠ 0 := standard_ne R
    unfold hubble
    field_simp
  have he : |b-P.prediction e R x| = |w.2 - z.2| / ‖P.slopeAt (DeSitter.rate c t)‖ := by
    rw [P.prediction_congr e hs]
    have hf : P.prediction e (DeSitter.rate c t) x = P.projectSample e z :=
      (P.experiment_signal e M hc h).symm
    rw [hf]
    unfold b z projectSample
    rw [P.experiment_rate]
    have hz : P.slopeAt (freeRate e w.1) = P.slopeAt (DeSitter.rate c t) := by
      unfold slopeAt
      rw [hs]
    rw [hz, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_nonneg (norm_nonneg _)]
  have hi := P.solve_bound e hx R b n
  rw [he] at hi
  change |hubble d * P.solve e R b n / α - hubble c| ≤ _
  rw [hc', ← sub_div, ← mul_sub, abs_div, abs_mul, standard_abs R,
    one_mul, abs_of_pos (P.coupling_pos e M)]
  exact div_le_div_of_nonneg_right hi (P.coupling_pos e M).le

theorem estimateH_exact {M : ℝ} (hc : c ≠ 0) (hM : |hubble c| ≤ M)
    (h : History s t (P.applied e c)) (n : ℕ) :
    |P.estimateH e M (P.experiment e M hc h) n - hubble c| ≤ (1/2:ℝ)^n * (1+M) := by
  have hu := P.estimateH_bound e hc hM h (P.experiment e M hc h) n
    (by rw [P.experiment_rate])
  rw [sub_self,abs_zero,zero_div,mul_zero,add_zero,coupling,
    abs_of_nonneg ((abs_nonneg _).trans hM), div_div_eq_mul_div] at hu
  have hp := P.cutoff_pos e
  convert hu using 1
  field_simp

end Protocol
#print axioms Protocol.estimateH_bound
#print axioms Protocol.estimateH_exact
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
