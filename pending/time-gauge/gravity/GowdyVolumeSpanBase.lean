import GowdyVolumeChartJoint

/-! # Ready launch packets

The signed band [-1,1] carries two scalar polynomial profiles. The
corresponding vector-valued packets are pure tensors. Multiplication
by k advances the exponent by one, including at the zero frequency. -/

noncomputable section
namespace ADM.Gowdy.VolumeSpan
open Filter History MeasureTheory Set VolumeProp VolumeTrace VolumeFlow VolumeCurrent VolumeChart
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem profile_mem (m : ℕ) :
    MemLp ((Icc (-1 : ℝ) 1).indicator (fun k => (k : ℂ)^m)) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Icc]
  apply MemLp.of_bound (Complex.continuous_ofReal.pow m).aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem measurableSet_Icc] with k hk
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hk)

def profile (m : ℕ) : Weyl.H := (profile_mem m).toLp _

theorem profile_ae (m : ℕ) :
    ⇑(profile m) =ᵐ[volume] (Icc (-1 : ℝ) 1).indicator (fun k => (k : ℂ)^m) :=
  (profile_mem m).coeFn_toLp

def packet (m : ℕ) (e : E) : Kin E := ArealFourier.tensor (profile m) e

theorem packet_ae (m : ℕ) (e : E) :
    ∀ᵐ k : ℝ, packet m e k = if k ∈ Icc (-1 : ℝ) 1 then (k : ℂ)^m • e else 0 := by
  filter_upwards [ArealFourier.tensor_ae (profile m) e,profile_ae m] with k hk hm
  rw [packet,hk,hm]
  by_cases h : k ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem h,if_pos h]
  rw [indicator_of_notMem h,zero_smul,if_neg h]

theorem packet_times (m : ℕ) (e : E) : TimesK (packet m e) (packet (m+1) e) := by
  filter_upwards [packet_ae m e,packet_ae (m+1) e] with k h₁ h₂
  rw [h₁,h₂]
  split
  · rw [pow_succ',mul_smul]
  rw [smul_zero]

theorem packet_band (m : ℕ) (e : E) : Band 1 (packet m e) := by
  filter_upwards [packet_ae m e] with k hk h
  rw [hk,if_neg h]

def Z (i : Bool) (e : E) : Kin E := packet i.toNat e

def X (i : Bool) (e : E) : Kin E := packet (i.toNat+1) e

theorem times (i : Bool) (e : E) : TimesK (Z i e) (X i e) :=
  packet_times _ _

theorem band_X (i : Bool) (e : E) : Band 1 (X i e) := packet_band _ _

theorem band_Z (i : Bool) (e : E) : Band 1 (Z i e) := packet_band _ _

theorem ready (i : Bool) (e : E) :
    TimesK (Z i e) (X i e) ∧ Band 1 (X i e) ∧ Band 1 (Z i e) ∧
      ∃ w : Kin E, TimesK (X i e) w ∧ Band 1 w :=
  ⟨times i e,band_X i e,band_Z i e,_,packet_times (i.toNat+1) e,packet_band _ _⟩

#print axioms profile
#print axioms profile_ae
#print axioms packet
#print axioms packet_ae
#print axioms packet_times
#print axioms packet_band
#print axioms Z
#print axioms X
#print axioms times
#print axioms band_X
#print axioms band_Z
#print axioms ready

end ADM.Gowdy.VolumeSpan
