import GowdyVolumeUVConcentration
import GowdyArealFourier
import GowdyArealWindowBase
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Scalar packet realization of the reflected Gumbel law -/

noncomputable section
namespace ADM.Gowdy.VolumeUVGamma
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxHeartbeats 700000

/-- In the measured coordinate, choose the nonnegative square root of the density. -/
theorem packet_of_density {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Measurable f) (hn : ∀ c, 0 ≤ f c)
    (he : μ = volume.withDensity (fun c => ENNReal.ofReal (f c))) :
    ∃ p : Weyl.H, ‖p‖ = 1 ∧ ArealWindow.law (Weyl.fourier p) = μ ∧
      ∀ᵐ c : ℝ, Weyl.fourier p c = (Real.sqrt (f c) : ℂ) := by
  have hi : Integrable f volume := by
    refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hn)).mpr ?_⟩
    have hu := measure_lt_top μ univ
    rw [he,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hu
    exact hu
  let F (c : ℝ) := (Real.sqrt (f c) : ℂ)
  have hs (c : ℝ) : ‖F c‖^2 = f c := by
    simp only [F,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hn c)]
  have hm : MemLp F 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      (Complex.measurable_ofReal.comp hf.sqrt).aestronglyMeasurable).mpr
    change Integrable (fun c => ‖F c‖^2) volume
    simpa only [hs] using hi
  let q : Weyl.H := hm.toLp F
  have hq : ArealWindow.law q = μ := by
    rw [he,ArealWindow.law]
    apply withDensity_congr_ae
    filter_upwards [hm.coeFn_toLp] with c hc
    change ENNReal.ofReal (‖q c‖^2) = ENNReal.ofReal (f c)
    rw [show q c = F c from hc,hs]
  have hu : ‖q‖^2 = 1 := by
    apply ENNReal.ofReal_eq_one.mp
    rw [← ArealWindow.law_univ,hq,measure_univ]
  refine ⟨Weyl.fourier.symm q,?_,?_,?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hu,one_pow])
  · rw [LinearIsometryEquiv.apply_symm_apply,hq]
  · rw [LinearIsometryEquiv.apply_symm_apply]
    exact hm.coeFn_toLp

/-- Every absolutely continuous probability law is a scalar Fourier packet law. -/
theorem packet_of_ac {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : μ ≪ volume) :
    ∃ p : Weyl.H, ‖p‖ = 1 ∧ ArealWindow.law (Weyl.fourier p) = μ := by
  have he : μ = volume.withDensity (fun c => ENNReal.ofReal (μ.rnDeriv volume c).toReal) := by
    refine (Measure.withDensity_rnDeriv_eq μ volume h).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [μ.rnDeriv_lt_top volume] with c hc
    exact (ENNReal.ofReal_toReal hc.ne).symm
  obtain ⟨p,hp,hl,_⟩ := packet_of_density (μ.measurable_rnDeriv volume).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) he
  exact ⟨p,hp,hl⟩

def noiseDensity (α c : ℝ) : ℝ :=
  Real.exp ((c/α - Real.eulerMascheroniConstant) -
    Real.exp (c/α - Real.eulerMascheroniConstant)) / α

theorem noise_density {α : ℝ} (ha : 0 < α) :
    noise α = volume.withDensity (fun c => ENNReal.ofReal (noiseDensity α c)) := by
  have hc : Continuous (noiseDensity α) := by unfold noiseDensity; fun_prop
  have hn (c : ℝ) : 0 ≤ noiseDensity α c := by unfold noiseDensity; positivity
  apply Measure.ext_of_Ioc
  intro l u h
  rw [withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc (a := l) (b := u))
      (Eventually.of_forall hn),
    ← intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun c => (noise α).real (Iic c)) (f' := noiseDensity α)
      (fun c _ => noise_Iic_deriv ha c)
      (hc.intervalIntegrable l u),
    ← measureReal_diff (Iic_subset_Iic.mpr h.le) measurableSet_Iic,Iic_diff_Iic,
    ofReal_measureReal]

theorem noise_ac {α : ℝ} (ha : 0 < α) : noise α ≪ volume := by
  rw [noise_density ha]
  exact withDensity_absolutelyContinuous _ _

theorem noise_packet_formula {α : ℝ} (ha : 0 < α) :
    ∃ p : Weyl.H, ‖p‖ = 1 ∧ ArealWindow.law (Weyl.fourier p) = noise α ∧
      ∀ᵐ c : ℝ, Weyl.fourier p c = (Real.sqrt (noiseDensity α c) : ℂ) := by
  refine packet_of_density ?_ ?_ (noise_density ha)
  · unfold noiseDensity
    fun_prop
  · intro c
    unfold noiseDensity
    positivity

theorem noise_packet {α : ℝ} (ha : 0 < α) :
    ∃ p : Weyl.H, ‖p‖ = 1 ∧ ArealWindow.law (Weyl.fourier p) = noise α :=
  packet_of_ac (noise_ac ha)

#print axioms packet_of_density
#print axioms packet_of_ac
#print axioms noiseDensity
#print axioms noise_density
#print axioms noise_ac
#print axioms noise_packet_formula
#print axioms noise_packet

end ADM.Gowdy.VolumeUVGamma
