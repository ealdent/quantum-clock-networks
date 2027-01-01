import GowdyVolumeTraceBase
import GowdyVolumeTraceScalar
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The continuous readout represents the Hilbert Fourier transform

The tensor case follows by ordinary integration. The bounded point traces
pass to the closure via an almost-everywhere convergent subsequence on the
output side. This does not impose separability on the fibre. -/

noncomputable section
namespace ADM.Gowdy.VolumeTrace
open History MeasureTheory Set Filter ArealFourier ArealWindow
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : ℝ} {x : Kin E}

omit [CompleteSpace E] in
theorem cut_tensor (R : ℝ) (f : Weyl.H) (v : E) :
    cut R (tensor f v) = tensor (cut R f) v := by
  apply Lp.ext
  filter_upwards [cut_ae R (tensor f v),tensor_ae (cut R f) v,
    cut_ae R f,tensor_ae f v] with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃]
  by_cases hk : k ∈ Icc (-R) R
  · rw [indicator_of_mem hk,indicator_of_mem hk,h₄]
  rw [indicator_of_notMem hk,indicator_of_notMem hk,zero_smul]

theorem T_tensor (R c : ℝ) (f : Weyl.H) (v : E) :
    T R c (tensor f v) = Weyl.integralF (cut R f) c • v := by
  rw [T_apply,← integral_indicator measurableSet_Icc,Weyl.integralF,
    mul_smul,← integral_smul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards [cut_ae R f,tensor_ae f v] with k hk ht
  rw [hk]
  by_cases h : k ∈ Icc (-R) R
  · rw [indicator_of_mem h,indicator_of_mem h,ht,smul_smul]
  rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero,zero_smul]

private theorem closed_readout (R : ℝ) :
    IsClosed {x : Kin E | ⇑(fourier (cut R x)) =ᵐ[volume] fun c => T R c x} := by
  apply IsSeqClosed.isClosed
  intro f y hf hy
  have hh : Tendsto (fun n => fourier (cut R (f n))) atTop (𝓝 (fourier (cut R y))) :=
    (fourier.continuous.tendsto _).comp (((cut R).continuous.tendsto _).comp hy)
  obtain ⟨φ,hφ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hh).exists_seq_tendsto_ae
  have he : ∀ᵐ c : ℝ, ∀ n : ℕ, fourier (cut R (f n)) c = T R c (f n) :=
    ae_all_iff.mpr hf
  filter_upwards [ha,he] with c hc hs
  have ht := ((T R c).continuous.tendsto y).comp (hy.comp hφ.tendsto_atTop)
  exact tendsto_nhds_unique hc (ht.congr' (Eventually.of_forall fun n => (hs (φ n)).symm))

theorem T_cut_ae (R : ℝ) (x : Kin E) :
    ⇑(fourier (cut R x)) =ᵐ[volume] fun c => T R c x := by
  refine tensor_induction (fun y => ⇑(fourier (cut R y)) =ᵐ[volume] fun c => T R c y)
    (closed_readout R) ?_ ?_ x
  · intro y z hy hz
    rw [map_add,map_add]
    filter_upwards [Lp.coeFn_add (fourier (cut R y)) (fourier (cut R z)),hy,hz] with c h hyc hzc
    rw [h,Pi.add_apply,hyc,hzc,map_add]
  · intro f v
    rw [cut_tensor,fourier_tensor]
    filter_upwards [tensor_ae (Weyl.fourier (cut R f)) v,
      scalar_formula (cut_integrable R f)] with c h hc
    rw [h,hc,T_tensor]

theorem T_ae (hx : Band R x) :
    ⇑(fourier x) =ᵐ[volume] fun c => T R c x := by
  simpa only [hx.cut_eq] using T_cut_ae R x

#print axioms cut_tensor
#print axioms T_tensor
#print axioms T_cut_ae
#print axioms T_ae

end ADM.Gowdy.VolumeTrace
