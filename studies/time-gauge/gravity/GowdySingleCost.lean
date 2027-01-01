import GowdySingleWeak
import GowdySpectrumPhysical

/-! # Escaping physical resource distributions, including the accumulated metric

Any fixed strict interval gives a cost distribution for the input via
the actual spectral measure. These are preparation costs, not extra
readouts made in the endpoint protocol.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum Operator.Spectrum.Occupation
open scoped Classical ENNReal

theorem band_finite {J : Type*} (b : HilbertBasis J ℂ (↥fixed)) {S : Set J}
    (hS : S.Finite) (x : fixed) :
    ‖Coordinates.band b S x‖^2 = ∑ w ∈ hS.toFinset, ‖⟪b w,x⟫_ℂ‖^2 := by
  have hs := Coordinates.band_norm b S x
  rw [←hs.tsum_eq,tsum_eq_sum (s:=hS.toFinset)]
  · exact Finset.sum_congr rfl fun w hw => Set.indicator_of_mem ((hS.mem_toFinset).mp hw) _
  · exact fun w hw => Set.indicator_of_notMem (fun h => hw ((hS.mem_toFinset).mpr h)) _

namespace Resolves
variable {ι : Type*} {L : Filter ι} [L.NeBot] {K : Set Point} {x : ι → fixed} {T : ι → Reader}
  (h : Resolves L K x T) (hi : K.Infinite)
include h hi

theorem small_band {J : Type*} (b : HilbertBasis J ℂ (↥fixed)) {S : Set J}
    (hS : S.Finite) : Tendsto (fun n => ‖Coordinates.band b S (x n)‖^2) L (𝓝 0) := by
  simp only [band_finite b hS]
  have hs (w : J) : Tendsto (fun n => ‖⟪b w,x n⟫_ℂ‖^2) L (𝓝 0) := by
    simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0),norm_inner_symm (x := x _)]
      using (h.weak hi (b w)).norm.pow 2
  simpa only [Finset.sum_const_zero] using
    tendsto_finset_sum (f:=fun w n => ‖⟪b w,x n⟫_ℂ‖^2)
      (a:=fun _ => (0:ℝ)) hS.toFinset (fun w _ => hs w)

/-- The free number weighted by integer mode frequency escapes every
fixed budget in probability, without a finite harmonic hypothesis. -/
theorem weight_escape (N : ℕ) :
    Tendsto (fun n => ‖Coordinates.band fixedBasis {w | weight w.val ≤ N} (x n)‖^2)
      L (𝓝 0) :=
  h.small_band hi fixedBasis (finite_weight N)

variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

/-- Every fixed strict forward geometric spectral law escapes to +∞. -/
theorem gamma_forward (hat : a < t) (R : ℝ) :
    Tendsto (fun n => measurement hs ha ht (x n) (Set.Iic R)) L (𝓝 0) := by
  have hf : (Spectrum.reading hs ha ht ⁻¹' (Set.Iic R)).Finite := by
    rw [Spectrum.reading,if_pos hat]
    exact finite_sublevel hs ha ht hat R
  have e := ENNReal.tendsto_ofReal (h.small_band hi (Spectrum.basis hs ha ht) hf)
  rw [ENNReal.ofReal_zero] at e
  exact e.congr' (Eventually.of_forall fun n => (measurement_born hs ha ht _
    measurableSet_Iic).symm)

/-- Reversing the orientation reverses the divergence of the measured
change of the spatial mean, with the same input and any sign of R. -/
theorem gamma_reverse (hta : t < a) (R : ℝ) :
    Tendsto (fun n => measurement hs ha ht (x n) (Set.Ici R)) L (𝓝 0) := by
  have hf : (Spectrum.reading hs ha ht ⁻¹' (Set.Ici R)).Finite := by
    rw [Spectrum.reading,if_neg hta.not_gt,if_pos hta]
    apply (finite_sublevel hs ht ha hta (-R)).subset
    intro w hw
    change R ≤ -eigenvalue (accumulated hs ht ha) w at hw
    change eigenvalue (accumulated hs ht ha) w ≤ -R
    linarith only [hw]
  have e := ENNReal.tendsto_ofReal (h.small_band hi (Spectrum.basis hs ha ht) hf)
  rw [ENNReal.ofReal_zero] at e
  exact e.congr' (Eventually.of_forall fun n => (measurement_born hs ha ht _
    measurableSet_Ici).symm)

end Resolves

#print axioms Resolves.weight_escape
#print axioms Resolves.gamma_forward
#print axioms Resolves.gamma_reverse

end ADM.Gowdy.Single
