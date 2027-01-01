import GowdyVolumeGramLawTrace

/-! # Exact density and finite-window probabilities of the sharp packet -/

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

theorem double_inner {g : ℝ → E} (hg : IntegrableOn g (Icc (0:ℝ) 1)) :
    (∫ p in Icc (0:ℝ) 1, ∫ q in Icc (0:ℝ) 1, ⟪g p,g q⟫_ℂ) =
      ⟪∫ p in Icc (0:ℝ) 1, g p, ∫ q in Icc (0:ℝ) 1, g q⟫_ℂ := by
  let v := ∫ p in Icc (0:ℝ) 1, g p
  refine Eq.trans (b := ∫ p in Icc (0:ℝ) 1, conj ⟪v,g p⟫_ℂ) ?_ ?_
  · apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    exact (integral_inner (𝕜 := ℂ) hg (g p)).trans (inner_conj_symm (g p) v).symm
  rw [integral_conj,integral_inner hg,inner_conj_symm]

variable {N : ℕ} [NeZero N] (A : Lattice N E) (v : fixed A) {s l r : ℝ}

theorem density_formula (hs : 0 < s) (t c : ℝ) :
    ‖T (|s|+1) c ((history (physical A)).U 0 t (X v s))‖^2 =
      density (kernel A v s t) t c := by
  rw [trace,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
    Real.sq_sqrt (by positivity),inv_mul_eq_div,density]
  have he := double_inner (amplitude_integrable A v hs t c)
  simp_rw [pair] at he
  rw [he]
  exact congrArg (fun a : ℝ => a / (2*Real.pi))
    (inner_self_eq_norm_sq (𝕜 := ℂ) (∫ p in Icc (0:ℝ) 1, amplitude A v s t c p)).symm

theorem derivative (hs : 0 < s) (t c : ℝ) :
    HasDerivAt (fun y => law (physical A) (X v s) (t,y))
      (density (kernel A v s t) t c) c := by
  rw [← density_formula A v hs]
  simp only [law,below,slice_apply]
  exact VolumeTrace.derivative ((X_support v s).evolve (physical A) 0 t).band c

theorem below_eq (hs : 0 < s) (t : ℝ) (hlr : l ≤ r) :
    below (physical A) (X v s) t r - below (physical A) (X v s) t l =
      ∫ c in Ioc l r, density (kernel A v s t) t c := by
  rw [← below_integral (physical A) (X_band v s),intervalIntegral.integral_of_le hlr]
  simp_rw [density_formula A v hs]

theorem law_eq (hs : 0 < s) (t : ℝ) (hlr : l ≤ r) :
    law (physical A) (X v s) (t,r) - law (physical A) (X v s) (t,l) =
      ∫ c in Ioc l r, density (kernel A v s t) t c :=
  below_eq A v hs t hlr

theorem integrable (hs : 0 < s) (t : ℝ) : Integrable (density (kernel A v s t) t) := by
  have hi := T_integrable_sq ((X_support v s).evolve (physical A) 0 t).band
  simp_rw [density_formula A v hs] at hi
  exact hi

theorem total_mass (hs : 0 < s) (t : ℝ) :
    (∫ c, density (kernel A v s t) t c) = ‖v‖^2 := by
  have he := VolumeTrace.probability MeasurableSet.univ
    ((X_support v s).evolve (physical A) 0 t).band
  rw [ArealWindow.event_univ,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
    X_norm,setIntegral_univ] at he
  simp_rw [density_formula A v hs] at he
  exact he.symm

#print axioms double_inner
#print axioms density_formula
#print axioms derivative
#print axioms below_eq
#print axioms law_eq
#print axioms integrable
#print axioms total_mass

end ADM.Gowdy.VolumeGramLaw
