import GowdyVolumeSubtractSeparate
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Time integration puts every packet in the reciprocal domain

The action-averaged packet has a strong derivative given by the endpoint
difference. Passing a sequence of secants to almost every scale identifies
its reciprocal exactly, without a hypothesis at k = 0. -/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeFlow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Weyl (phase)

def slab (s : ℝ) (x : Kin E) : Kin E := ∫ r in (0:ℝ)..s, run r x

theorem run_slab (s t : ℝ) (x : Kin E) :
    run t (slab s x) = slab (t+s) x - slab t x := by
  have hc := run_cont x
  have he := (run t).toLinearIsometry.toContinuousLinearMap.intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 s)
  change (∫ r in (0:ℝ)..s, run t (run r x)) = run t (slab s x) at he
  simp only [← run_add] at he
  rw [← he,intervalIntegral.integral_comp_add_left (fun r => run r x) t,add_zero]
  have hv := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t (t+s))
  exact eq_sub_of_add_eq' hv

theorem slab_deriv (t : ℝ) (x : Kin E) : HasDerivAt (fun s => slab s x) (run t x) t :=
  intervalIntegral.integral_hasDerivAt_right ((run_cont x).intervalIntegrable 0 t)
    (run_cont x).stronglyMeasurable.stronglyMeasurableAtFilter (run_cont x).continuousAt

theorem run_slab_deriv (s : ℝ) (x : Kin E) :
    HasDerivAt (fun t => run t (slab s x)) (run s x - x) 0 := by
  have hd := ((slab_deriv (0+s) x).scomp (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).add_const s)).sub (slab_deriv 0 x)
  simpa only [Function.comp_apply,one_smul,zero_add,run_zero,run_slab] using hd

variable {x y : Kin E}

omit [CompleteSpace E] in
private theorem phase_slope (k : ℝ) (x : E) :
    HasDerivAt (fun r => phase (-r/k) • x) ((((-1/k:ℝ):ℂ) * Complex.I) • x) 0 := by
  have hd := (phase_deriv ((hasDerivAt_id' (0:ℝ)).neg.div_const k)).smul_const x
  simpa only [Pi.neg_apply,neg_zero,zero_div,Weyl.phase_zero,one_mul] using hd

private theorem secant_ae (s : ℝ) (x : Kin E) :
    ⇑(slope (fun t => run t x) (0:ℝ) s) =ᵐ[volume]
      fun k => slope (fun r => phase (-r/k) • x k) (0:ℝ) s := by
  simp only [slope_def_module,sub_zero,run_zero,neg_zero,zero_div,Weyl.phase_zero,one_smul]
  filter_upwards [Lp.coeFn_smul s⁻¹ (run s x - x),Lp.coeFn_sub (run s x) x,run_ae s x]
    with k h h' h''
  rw [h,Pi.smul_apply,h',Pi.sub_apply,h'']

theorem run_domain (h : HasDerivAt (fun t => run t x) y 0) :
    TimesK (Complex.I • y) x := by
  let r : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hr : Tendsto r atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show r n ≠ 0 by unfold r; positivity⟩
  have hd := (hasDerivAt_iff_tendsto_slope.mp h).comp hr
  obtain ⟨φ,hφ,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hd).exists_seq_tendsto_ae
  have he : ∀ᵐ k : ℝ, ∀ n : ℕ, slope (fun t => run t x) (0:ℝ) (r n) k =
      slope (fun a => phase (-a/k) • x k) (0:ℝ) (r n) :=
    ae_all_iff.mpr fun n => secant_ae _ _
  have h₀ : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hlim,he,h₀,Lp.coeFn_smul Complex.I y] with k hk hi hn hy
  have hp := (hasDerivAt_iff_tendsto_slope.mp (phase_slope k (x k))).comp
    (hr.comp hφ.tendsto_atTop)
  have hv : y k = (((-1/k:ℝ):ℂ) * Complex.I) • x k :=
    tendsto_nhds_unique hk (hp.congr' (Eventually.of_forall fun n => (hi (φ n)).symm))
  rw [hy,Pi.smul_apply,hv,smul_smul,smul_smul]
  suffices hs : (k:ℂ) * Complex.I * (((-1/k:ℝ):ℂ) * Complex.I) = 1 by rw [hs,one_smul]
  rw [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one]
  have hkc : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem slab_domain (s : ℝ) (x : Kin E) :
    TimesK (Complex.I • (run s x - x)) (slab s x) := run_domain (run_slab_deriv s x)

#print axioms slab
#print axioms run_slab
#print axioms slab_deriv
#print axioms run_slab_deriv
#print axioms run_domain
#print axioms slab_domain

end ADM.Gowdy.VolumeSubtract
