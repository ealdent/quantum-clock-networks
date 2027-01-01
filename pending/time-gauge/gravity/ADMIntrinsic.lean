import ADMScale
import ADMVolumeOperators

/-!
# An intrinsic test for the metric-dependent shift

On the whole polynomial wave domain, the commutator of the unit-lapse
Hamiltonian and the total volume recovers the metric dilation. That
commutator centralizes the fixed shifts. Its bracket with the dynamical
shift detects the inverse metric inside the spatial descriptor.
-/

noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

theorem volume_dilation (z : Q) :
    (kernel 1).A z (region.mom z metric.v) =
      (-1 / 4 : ℝ) • metricDilation.X z := by
  rw [kernel_A, metric_volume_mom, unpack_pack, volume_symbol, dilation_X, one_mul]
  funext j
  rcases j with _ | ⟨a,b⟩
  · exact (smul_zero (-1 / 4 : ℝ)).symm
  · change ((-1 / 4 : ℝ) • (1 : R)) * (g z).q a b = (-1 / 4 : ℝ) • (g z).q a b
    rw [smul_mul_assoc, one_mul]

theorem gamma_dilation (U : L) (z : Q) (p : Poly L) :
    Poly.ev (region.calculus.value z)
        (Poly.gamma (region.normal (kernel 1) U).N (.atom metric.v) p) =
      (-1 / 4 : ℝ) * Poly.ev (region.calculus.value z) (Poly.delta metricDilation.S p) := by
  have sym := (region.normal (kernel 1) U).sym z
  rw [sym.gamma_value, sym.symm,
    region.calculus.delta_value z _ _ (metricDilation.value z)]
  change pairing (region.calculus.grad z p) ((kernel 1).A z (region.mom z metric.v)) = _
  rw [volume_dilation, map_smul, smul_eq_mul]
  rfl

/-- This commutator is independent of the potential density. -/
theorem volume_generator (U : L) :
    Positivity.comm (Calculus.H region.locality (region.normal (kernel 1) U))
      volumeMultiplier = (Complex.I / 2) • E := by
  apply LinearMap.ext
  intro p
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  rw [volumeMultiplier, Positivity.comm_wave, E, LinearMap.smul_apply, Calculus.D_wave]
  change -2 * Domain.amp _ _ _ z =
    Complex.I / 2 * (-Complex.I * Domain.amp _ _ _ z)
  rw [← mul_assoc (Complex.I / 2), div_mul_eq_mul_div, mul_neg, Complex.I_mul_I, neg_neg]
  simp only [Domain.amp, gamma_dilation, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

theorem HV (u : Interaction) (Λ : ℝ) :
    H u Λ 1 * volumeMultiplier - volumeMultiplier * H u Λ 1 = (Complex.I / 2) • E :=
  volume_generator (potentialDensity u Λ 1)

#print axioms volume_dilation
#print axioms gamma_dilation
#print axioms volume_generator
#print axioms HV
end ADM.Quantum
