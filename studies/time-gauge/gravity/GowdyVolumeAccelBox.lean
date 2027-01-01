import GowdyVolumeAccelLayers
import GowdyVolumeTraceScalar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.RealDeriv

/-! # Compact momentum preparations with finite log-volume moment -/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor VolumeFlow Filter Real MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Set

private theorem box_mem (l r : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp ((Icc l r).indicator f) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Icc]
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable D
    ((ae_restrict_mem measurableSet_Icc).mono hD)

def box (l r : ℝ) {f : ℝ → ℂ} (hf : Continuous f) : Weyl.H := (box_mem l r hf).toLp _

variable {f g : ℝ → ℂ} {l r : ℝ}

theorem box_ae (l r : ℝ) (hf : Continuous f) :
    ⇑(box l r hf) =ᵐ[volume] (Icc l r).indicator f :=
  (box_mem l r hf).coeFn_toLp

theorem box_integrable (l r : ℝ) (hf : Continuous f) : Integrable ⇑(box l r hf) :=
  ((hf.integrableOn_Icc (μ := volume)).integrable_indicator measurableSet_Icc).congr
    (box_ae l r hf).symm

theorem box_nonzero (hlr : l < r) (hf : Continuous f)
    (h : ∀ k ∈ Ioo l r, k ≠ 0 → f k ≠ 0) : box l r hf ≠ 0 := by
  intro h0
  have he := box_ae l r hf
  rw [h0] at he
  have hn : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  have ha : ∀ᵐ k : ℝ, k ∉ Ioo l r := by
    filter_upwards [he,hn,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with k hk hne hk' hm
    rw [indicator_of_mem (Ioo_subset_Icc_self hm),hk'] at hk
    exact h k hm hne hk.symm
  have hb : volume (Ioo l r) = 0 := by simpa only [ae_iff,not_not] using ha
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hlr)).ne' hb

theorem box_formula (hlr : l ≤ r) (hf : Continuous f) (q : ℝ) :
    Weyl.integralF (box l r hf) q = (((√(2*Real.pi))⁻¹:ℝ):ℂ) *
      (∫ k in l..r, Weyl.phase (-q*k) * f k) := by
  rw [Weyl.integralF,intervalIntegral.integral_of_le hlr,
    ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
  congr 1
  apply integral_congr_ae
  filter_upwards [box_ae l r hf] with k hk
  rw [hk]
  by_cases h : k ∈ Icc l r <;> simp [h]

theorem phase_derivative (q k : ℝ) :
    HasDerivAt (fun t => Weyl.phase (-q*t))
      ((-(q:ℂ)*Complex.I) * Weyl.phase (-q*k)) k := by
  have h := (((hasDerivAt_id' k).const_mul (-q)).ofReal_comp.mul_const Complex.I).cexp
  simp only [mul_one,Complex.ofReal_neg] at h
  exact h.congr_deriv (by rw [mul_comm]; rfl)

theorem box_parts (hlr : l ≤ r) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ k, HasDerivAt f (g k) k) (hl : f l = 0) (hr : f r = 0) (q : ℝ) :
    Weyl.integralF (box l r hg) q =
      (q:ℂ)*Complex.I * Weyl.integralF (box l r hf) q := by
  have hc : Continuous (fun t : ℝ => (-(q:ℂ)*Complex.I) * Weyl.phase (-q*t)) :=
    continuous_const.mul (Weyl.phase_cont.comp (continuous_const.mul continuous_id))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun k _ => phase_derivative q k) (fun k _ => hd k)
    (hc.intervalIntegrable l r) (hg.intervalIntegrable l r)
  simp only [hr,hl,mul_zero,mul_assoc,intervalIntegral.integral_const_mul] at h
  rw [box_formula hlr hg,box_formula hlr hf,h]
  ring


#print axioms box
#print axioms box_ae
#print axioms box_integrable
#print axioms box_nonzero
#print axioms box_formula
#print axioms phase_derivative
#print axioms box_parts
end ADM.Gowdy.VolumeAccel
