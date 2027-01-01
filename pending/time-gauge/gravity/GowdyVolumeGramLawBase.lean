import GowdyVolumeGramBase
import GowdyVolumeSharp

/-! # Unit-square kernel readout

The variables of the kernel are offsets from the carrier. The linear
drift of the signed-scale history is included in the Fourier phase.
Continuity of the kernel is needed only on the closed unit square. -/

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

def square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

def Regular (L : ℝ → ℝ → ℂ) : Prop :=
  ContinuousOn (fun z => L z.1 z.2) square

def density (L : ℝ → ℝ → ℂ) (t c : ℝ) : ℝ :=
  (∫ p in Icc (0:ℝ) 1, ∫ q in Icc (0:ℝ) 1,
     phase ((3/4*t-c)*(q-p)) * L p q).re / (2*Real.pi)

def integrand (L : ℝ → ℝ → ℂ) (t c : ℝ) (z : ℝ × ℝ) : ℂ :=
  phase ((3/4*t-c)*(z.2-z.1)) * L z.1 z.2

variable {L M : ℝ → ℝ → ℂ}

theorem square_volume : (volume.prod volume) square = 1 := by
  rw [square,Measure.prod_prod,Real.volume_Icc]
  norm_num

theorem Regular.integrable (hL : Regular L) (t c : ℝ) :
    IntegrableOn (integrand L t c) square (volume.prod volume) := by
  have hp : Continuous (fun z : ℝ × ℝ => phase ((3/4*t-c)*(z.2-z.1))) :=
    Weyl.phase_cont.comp (by fun_prop)
  exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    (hp.continuousOn.mul hL)

theorem density_eq (hL : Regular L) (t c : ℝ) :
    density L t c = (∫ z in square, integrand L t c z ∂volume.prod volume).re /
      (2*Real.pi) := by
  rw [show (∫ z in square, integrand L t c z ∂volume.prod volume) =
    ∫ p in Icc (0:ℝ) 1, ∫ q in Icc (0:ℝ) 1, integrand L t c (p,q) from
      setIntegral_prod _ (hL.integrable t c)]
  rfl

theorem density_bound (hL : Regular L) (hM : Regular M) {ε : ℝ}
    (he : ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1, ‖L p q - M p q‖ ≤ ε)
    (t c : ℝ) : |density L t c - density M t c| ≤ ε / (2*Real.pi) := by
  have hu : (volume.prod volume).real square = 1 := by
    rw [measureReal_def,square_volume,ENNReal.toReal_one]
  have hs : (volume.prod volume) square < ⊤ := by rw [square_volume]; exact ENNReal.one_lt_top
  rw [density_eq hL,density_eq hM,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),
    ← Complex.sub_re,← integral_sub (hL.integrable t c) (hM.integrable t c)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Complex.abs_re_le_norm _).trans ?_
  have hb : ∀ z ∈ square, ‖integrand L t c z - integrand M t c z‖ ≤ ε := by
    intro z hz
    rw [integrand,integrand,← mul_sub,norm_mul,Weyl.phase_norm,one_mul]
    exact he _ hz.1 _ hz.2
  simpa only [hu,mul_one] using norm_setIntegral_le_of_norm_le_const hs hb

theorem density_continuous (hL : Regular L) :
    Continuous (fun x : ℝ × ℝ => density L x.1 x.2) := by
  have hi : Integrable (fun z : ℝ × ℝ => ‖L z.1 z.2‖)
      ((volume.prod volume).restrict square) := by
    exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (show ContinuousOn (fun z => L z.1 z.2) square from hL).norm
  have hc : Continuous (fun x : ℝ × ℝ =>
      ∫ z in square, integrand L x.1 x.2 z ∂volume.prod volume) := by
    refine continuous_of_dominated (F := fun x : ℝ × ℝ => integrand L x.1 x.2)
      (fun x => (hL.integrable x.1 x.2).aestronglyMeasurable) ?_ hi ?_
    · intro x
      refine Eventually.of_forall fun z => ?_
      change ‖integrand L x.1 x.2 z‖ ≤ ‖L z.1 z.2‖
      rw [integrand,norm_mul,Weyl.phase_norm,one_mul]
    refine Eventually.of_forall fun z => ?_
    have hh : Continuous (fun x : ℝ × ℝ => phase ((3/4*x.1-x.2)*(z.2-z.1))) :=
      Weyl.phase_cont.comp (by fun_prop)
    exact hh.mul continuous_const
  simp_rw [density_eq hL]
  exact (Complex.continuous_re.comp hc).div_const _

#print axioms square
#print axioms Regular
#print axioms density
#print axioms integrand
#print axioms square_volume
#print axioms Regular.integrable
#print axioms density_eq
#print axioms density_bound
#print axioms density_continuous

end ADM.Gowdy.VolumeGramLaw
