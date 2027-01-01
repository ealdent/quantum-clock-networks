import ADMVolumeSymbol
import ADMKernel
import MetricOrdering

/-!
# Symmetry of the ADM normal and the volume multiplier

The test wave is the total volume on the configuration space of positive
spatial metrics and a scalar. Neither the potential nor its variation
is constrained. The conclusion also covers every real coefficient of
the first-derivative metric dilation.
-/

noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler FieldTest
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

/-- The exact kinetic contraction of two smeared volumes at any lapse. -/
theorem gamma_volume (U : L) (N f h : R) (z : Q) :
    region.calculus.value z
      ((region.normal (kernel N) U).N (smearedVolume f) (smearedVolume h)) =
    -3 / 8 * region.calculus.value z (smearedVolume (N * f * h)) := by
  rw [((region.normal (kernel N) U).sym z).on_atom, volume_value]
  change pairing (region.mom z (smearedVolume f)) ((kernel N).A z
    (region.mom z (smearedVolume h))) = _
  rw [kernel_pairing, volume_mom, volume_mom, unpack_pack, unpack_pack, Symbol.test,
    volume_pair, map_smul, smul_eq_mul]
  rfl

theorem volume_gamma (U : L) (z : Q) :
    region.calculus.value z ((region.normal (kernel 1) U).N metric.v metric.v) =
      -3 / 8 * region.calculus.value z metric.v := by
  simpa only [one_mul, smeared_one] using gamma_volume U 1 1 1 z

def volumeWave := Positivity.atom region.calculus.value metric.v
def volumeMultiplier := Positivity.mult region.calculus.value metric.v

theorem volumeWave_ne : volumeWave ≠ 0 := by
  intro h
  have e : volumeWave.val (flat 0) = (region.calculus.value (flat 0) metric.v : ℂ) :=
    Positivity.atom_apply _ _ _
  rw [h] at e
  exact volume_nonzero (flat 0) (Complex.ofReal_eq_zero.mp e.symm)

/-- Explicit commutator in the function space, before choosing an inner product. -/
theorem volume_comm (U : L) :
    Positivity.comm (Calculus.H region.locality (region.normal (kernel 1) U))
      volumeMultiplier volumeWave = ((3 / 4 : ℝ) : ℂ) • volumeWave :=
  Positivity.comm_volume region.locality _ metric.v (volume_gamma U)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {j : Domain.Wave region.calculus.value →ₗ[ℂ] K}

theorem normal_volume_null (U : L)
    (hH : formSymmetric j (Calculus.H region.locality (region.normal (kernel 1) U)))
    (hv : formSymmetric j volumeMultiplier) : j volumeWave = 0 :=
  Positivity.volume_null region.locality _ metric.v (volume_gamma U) hH hv

theorem normal_no_faithful (U : L)
    (hH : formSymmetric j (Calculus.H region.locality (region.normal (kernel 1) U)))
    (hv : formSymmetric j volumeMultiplier) : ¬ Function.Injective j :=
  fun inj => volumeWave_ne (inj ((normal_volume_null U hH hv).trans (map_zero j).symm))

/-- Add β times the real derivative in the direction (q,0). No separate
    symmetry of the derivative or of the uncorrected normal is assumed. -/
def orderedNormal (U : L) (β : ℝ) :=
  Positivity.corrected region.locality (region.normal (kernel 1) U) β metricDilation.preserve

theorem ordered_volume_null (U : L) (β : ℝ)
    (hH : formSymmetric j (orderedNormal U β))
    (hv : formSymmetric j volumeMultiplier) : j volumeWave = 0 :=
  Positivity.corrected_null region.locality _ β metricDilation.preserve metric.v
    metric_dilation_rate (volume_gamma U) hH hv

theorem ordered_no_faithful (U : L) (β : ℝ)
    (hH : formSymmetric j (orderedNormal U β))
    (hv : formSymmetric j volumeMultiplier) : ¬ Function.Injective j :=
  fun inj => volumeWave_ne (inj ((ordered_volume_null U β hH hv).trans (map_zero j).symm))

#print axioms gamma_volume
#print axioms volume_gamma
#print axioms volumeWave_ne
#print axioms volume_comm
#print axioms normal_volume_null
#print axioms normal_no_faithful
#print axioms ordered_volume_null
#print axioms ordered_no_faithful
end ADM.Quantum
