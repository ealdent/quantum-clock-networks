import GowdyVolumeGramLawBase

/-! # Trace of a translated interval packet

The carrier appears as a common phase on both sides of the inner
product and cancels. Only differences of momentum offsets remain. -/

noncomputable section
namespace ADM.Gowdy.VolumeGramLaw
open Filter History MeasureTheory Set VolumeTrace VolumeFlow VolumeEscape VolumePack
open VolumeGraph VolumeSharp VolumeGram
open Weyl (phase)
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : Lattice N E) (v : fixed A) {s : ℝ}

def kernel (s t : ℝ) (p q : ℝ) : ℂ := K A v t (s+p) (s+q)

def amplitude (s t c : ℝ) (p : ℝ) : fixed A :=
  phase ((3/4*t-c)*(s+p)) • VolumeGram.wave A v t (s+p)

private theorem path_continuous (B : VolumeProp.Model E) (x : E) (hs : 0 < s) (t : ℝ) :
    ContinuousOn (fun p => VolumeProp.U B (s+p) 0 t x) (Icc (0:ℝ) 1) := by
  let g : ℝ → ℝ × ℝ × ℝ × E := fun p => (s+p,0,t,x)
  have hc : Continuous g := by unfold g; fun_prop
  have hm : MapsTo g (Icc 0 1) {z | z.1 ≠ 0} := fun p hp =>
    (add_pos_of_pos_of_nonneg hs hp.1).ne'
  have hv := (VolumeProp.joint B).comp hc.continuousOn hm
  simp only [Function.comp_def,g] at hv
  exact hv

theorem wave_continuous (hs : 0 < s) (t : ℝ) :
    ContinuousOn (fun p => VolumeGram.wave A v t (s+p)) (Icc (0:ℝ) 1) :=
  path_continuous (physical A) v hs t

theorem kernel_regular (hs : 0 < s) (t : ℝ) : Regular (kernel A v s t) := by
  have hc := wave_continuous A v hs t
  have hp : ContinuousOn (fun z : ℝ × ℝ => VolumeGram.wave A v t (s+z.1)) square :=
    hc.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hq : ContinuousOn (fun z : ℝ × ℝ => VolumeGram.wave A v t (s+z.2)) square :=
    hc.comp continuous_snd.continuousOn (fun _ h => h.2)
  exact hp.inner hq

theorem amplitude_integrable (hs : 0 < s) (t c : ℝ) :
    IntegrableOn (amplitude A v s t c) (Icc (0:ℝ) 1) := by
  have hp : Continuous (fun p : ℝ => phase ((3/4*t-c)*(s+p))) :=
    Weyl.phase_cont.comp (by fun_prop)
  exact ContinuousOn.integrableOn_compact isCompact_Icc
    (hp.continuousOn.smul (wave_continuous A v hs t))

private theorem translate_window {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (g : ℝ → B) (s : ℝ) :
    (∫ k in Icc s (s+1), g k) = ∫ p in Icc (0:ℝ) 1, g (s+p) := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show s ≤ s+1 by linarith),
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
    intervalIntegral.integral_comp_add_left,add_zero]

theorem trace (s t c : ℝ) :
    T (|s|+1) c ((history (physical A)).U 0 t (X v s)) =
      (((Real.sqrt (2*Real.pi))⁻¹ : ℝ) : ℂ) • ∫ p in Icc (0:ℝ) 1, amplitude A v s t c p := by
  let g (k : ℝ) := phase ((3/4*t-c)*k) • VolumeGram.wave A v t k
  have he : (∫ k : ℝ, phase (-c*k) • (VolumeFlow.total (physical A) 0 t (X v s)) k) =
      ∫ k in Icc s (s+1), g k := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [total_ae (physical A) 0 t (X v s),X_ae v s] with k hu hx
    rw [hu,hx,sub_zero]
    by_cases hk : k ∈ Icc s (s+1)
    · rw [indicator_of_mem hk,if_pos hk,smul_smul,← Weyl.phase_add,
        show -c*k + 3/4*t*k = (3/4*t-c)*k by ring]
      rfl
    rw [indicator_of_notMem hk,if_neg hk,map_zero,smul_zero,smul_zero]
  rw [T_integral ((X_support v s).evolve (physical A) 0 t).band]
  change (((Real.sqrt (2*Real.pi))⁻¹ : ℝ) : ℂ) •
    (∫ k : ℝ, phase (-c*k) • (VolumeFlow.total (physical A) 0 t (X v s)) k) = _
  rw [he,translate_window g s]
  rfl

theorem pair (s t c p q : ℝ) :
    ⟪amplitude A v s t c p, amplitude A v s t c q⟫_ℂ =
      phase ((3/4*t-c)*(q-p)) * kernel A v s t p q := by
  rw [amplitude,amplitude,inner_smul_left,inner_smul_right,← mul_assoc,
    show ∀ x, conj (phase x) = phase (-x) from Weyl.phase_star,← Weyl.phase_add,
    show -((3/4*t-c)*(s+p)) + (3/4*t-c)*(s+q) = (3/4*t-c)*(q-p) by ring]
  rfl

#print axioms kernel
#print axioms amplitude
#print axioms wave_continuous
#print axioms kernel_regular
#print axioms amplitude_integrable
#print axioms trace
#print axioms pair

end ADM.Gowdy.VolumeGramLaw
