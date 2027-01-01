import GowdyArealMassBase
import GowdyArealActionRates

/-! # Integrated log-area Hamiltonian of the homogeneous pair

Multiplication by R changes the generator from area to log area.
The slope term is unchanged by subtracting spatial means. -/

noncomputable section
namespace ADM.Gowdy.ArealMass
open Real Back Cauchy ArealMean
open OrbitFourier (mean)
set_option maxHeartbeats 760000

variable {ε L R s T : ℝ} {d e : Data} {f : Wave}

open ArealAction (canonical hamiltonian)

/-- Integrated generator of log area at the physical area R. -/
def logHamiltonian (ε L R : ℝ) (d : Data) :=
  ∫ x in 0..2*π, R * hamiltonian ε L R (ε * L * d.p x) (deriv d.g x)

theorem canonical_trace (ε : ℝ) {φ : Field} (h : Trace d (R/L) φ) (x : ℝ) :
    canonical ε L φ R x = ε * L * d.p x := by
  rw [canonical,ArealForm.u]
  exact congrArg (ε * L * ·) (h x).2

theorem logHamiltonian_trace (ε : ℝ) {φ : Field} (h : Trace d (R/L) φ) :
    (∫ x in 0..2*π, R * hamiltonian ε L R (canonical ε L φ R x) (dx φ (R/L,x))) =
      logHamiltonian ε L R d := by
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [canonical_trace ε h,h.dx_eq]

theorem theta_trace (ε : ℝ) {φ : Field} (h : Trace d (R/L) φ)
    {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ x in 0..2*π, canonical ε L φ R x * w x) =
      theta ε L (center d) (fun x => w x - mean w) + p₀ ε L d * mean w := by
  rw [← theta_split ε L d hw]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [canonical_trace ε h]

theorem logHamiltonian_eq (ε : ℝ) (hL : 0 < L) (hR : 0 < R) (d : Data) :
    logHamiltonian ε L R d =
      ε * (ε * L)^2 / (2 * L) * (∫ x in 0..2*π, (d.p x)^2) +
      ε * R^2 / (2 * L) * (∫ x in 0..2*π, (deriv d.g x)^2) := by
  have hp := d.p1.continuous.pow 2
  have hg := (d.g2.continuous_deriv (by norm_num)).pow 2
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((continuous_const.mul hp).intervalIntegrable _ _)
      ((continuous_const.mul hg).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  unfold hamiltonian
  field_simp

/-- In particular this holds for each physical orientation ε = ±1.
The algebraic splitting itself does not require fixing the sign. -/
theorem hamiltonian_split (ε : ℝ) (hL : 0 < L) (hR : 0 < R) (d : Data) :
    logHamiltonian ε L R d =
      logHamiltonian ε L R (center d) + ε * (p₀ ε L d)^2 / (2 * M L) := by
  have he : ε * (ε * L)^2 / (2 * L) * (totalP d * mean d.p) =
      ε * (p₀ ε L d)^2 / (2 * M L) := by
    rw [p₀,totalP_eq,M]
    field_simp
  rw [logHamiltonian_eq ε hL hR d,logHamiltonian_eq ε hL hR (center d),
    square_split d,← he]
  simp_rw [center_deriv]
  ring

theorem physical_split (ε : ℝ) (hL : 0 < L) (hR : 0 < R) (f : Wave) :
    (∫ x in 0..2*π, R * hamiltonian ε L R (canonical ε L f.field R x)
      (dx f.field (R/L,x))) =
    (∫ x in 0..2*π, R * hamiltonian ε L R (canonical ε L (centerWave f).field R x)
      (dx (centerWave f).field (R/L,x))) +
      ε * (p₀ ε L (snapshot f.smooth (div_pos hR hL)))^2 / (2 * M L) := by
  have h := snapshot_trace f.smooth (div_pos hR hL)
  rw [logHamiltonian_trace ε h,
    logHamiltonian_trace ε (centerWave_trace (f := f) h (div_pos hR hL))]
  exact hamiltonian_split ε hL hR _

/-- The derivative of the homogeneous term with respect to its canonical momentum. -/
theorem homogeneous_rate (ε L p : ℝ) :
    HasDerivAt (fun b : ℝ => ε * b^2 / (2 * M L)) (ε * p / M L) p := by
  convert (((hasDerivAt_id' p).pow 2).const_mul ε).div_const (2 * M L) using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

#print axioms logHamiltonian
#print axioms canonical_trace
#print axioms logHamiltonian_trace
#print axioms theta_trace
#print axioms logHamiltonian_eq
#print axioms hamiltonian_split
#print axioms physical_split
#print axioms homogeneous_rate

end ADM.Gowdy.ArealMass
