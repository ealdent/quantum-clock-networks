import GowdyArealMixBase

/-! # The mean-field canonical transformation with moving area and scale

The constant Fourier mode uses the original field and its integrated
momentum. The remaining data are normalized. The exact differential of
the homogeneous endpoint shifts the coefficient of the log-scale velocity.
-/
noncomputable section
namespace ADM.Gowdy.ArealMix
open Filter MeasureTheory Real Cauchy ArealMean ArealMass ArealReduction
open OrbitFourier (mean)
open ArealCanonical (Q P)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {ε L R s c : ℝ} {d : Data} {φ γ : Field}

/-- The signed homogeneous endpoint. -/
def counter (ε L m : ℝ) := ε * M L * m^2 / 4

def dCounter (ε L m dℓ dm : ℝ) := counter ε L m * dℓ + ε * M L * m * dm / 2

def shifted (ε L m piL : ℝ) := piL - counter ε L m

/-- Area generator with the canonical homogeneous momentum held fixed. -/
def hamiltonian (ε R : ℝ) (z : Data) (p ℓ : ℝ) :=
  energyAt ε R z ℓ + ε * p^2 / (2 * M (exp ℓ) * R)

theorem hamiltonian_log (ε R : ℝ) (hL : 0 < L) (z : Data) (p : ℝ) :
    hamiltonian ε R z p (log L) =
      energyAt ε R z (log L) + ε * p^2 / (2 * M L * R) := by
  rw [hamiltonian, exp_log hL]

/-- The subtraction is a true differential, including variations of the scale. -/
theorem counter_rate (ε : ℝ) {l u : ℝ → ℝ} {a dl du : ℝ} (hl : HasDerivAt l dl a)
    (hu : HasDerivAt u du a) (hp : 0 < l a) :
    HasDerivAt (fun b => counter ε (l b) (u b))
      (dCounter ε (l a) (u a) (deriv (fun b => log (l b)) a) du) a := by
  refine ((((hl.const_mul (2*π)).const_mul ε).mul (hu.pow 2)).div_const 4).congr_deriv ?_
  rw [(hl.log hp.ne').deriv]
  simp only [dCounter, counter, M, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  field_simp
  ring

/-- Arbitrary variation of the normalized position, including a change of area. -/
def dQ (R dR : ℝ) (g w : ℝ → ℝ) (x : ℝ) := dR/(2*√R) * g x + √R * w x

theorem mean_dQ (R dR : ℝ) {g w : ℝ → ℝ} (hg : Continuous g) (hw : Continuous w) :
    mean (dQ R dR g w) = dR/(2*√R) * mean g + √R * mean w := by
  unfold dQ mean
  rw [intervalIntegral.integral_add ((continuous_const.mul hg).intervalIntegrable _ _)
    ((continuous_const.mul hw).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

theorem pairing_split (d : Data) {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ x in 0..2*π, d.p x * w x) =
      (∫ x in 0..2*π, (center d).p x * (w x - mean w)) + 2*π * mean d.p * mean w := by
  simpa only [ArealMass.theta, p₀_eq, M, one_mul, mul_one] using theta_split 1 1 d hw

theorem wave_split (ε L R dR : ℝ) (d : Data) {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ x in 0..2*π, (normalize ε L R d).p x * dQ R dR d.g w x) =
      (∫ x in 0..2*π, (center (normalize ε L R d)).p x *
        dQ R dR (center d).g (fun y => w y - mean w) x) +
      2*π * P ε L R (mean d.g) (mean d.p) *
        (dR/(2*√R) * mean d.g + √R * mean w) := by
  have hc : Continuous (dQ R dR d.g w) :=
    (continuous_const.mul d.g2.continuous).add (continuous_const.mul hw)
  rw [pairing_split _ hc, (mean_normalize ε L R d).2, mean_dQ _ _ d.g2.continuous hw]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [dQ, center]
  ring

private theorem mean_energy (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (m v : ℝ) :
    2*π*ε * ArealCanonical.energy L R (Q R m) (P ε L R m v) 0 =
      ε * (ε * M L * v)^2 / (2 * M L * R) + ε * M L * m * (v + m/2) / (2 * R) := by
  rw [show (0:ℝ) = Q R 0 by simp [Q], ArealCanonical.energy_eq hε hL hR]
  simp only [ArealCanonical.E, M, mul_pow, hε]
  field_simp
  ring

private theorem mean_pairing (hR : 0 < R) (ε L m v dR dm : ℝ) :
    2*π * P ε L R m v * (dR/(2*√R) * m + √R * dm) =
      ε * M L * v * dm + ε * M L * m * dm / 2 +
      ε * M L * m * (v + m/2) / (2 * R) * dR := by
  unfold P M
  have hs := sqrt_pos.mpr hR
  field_simp
  rw [sq_sqrt hR.le]
  ring

/-- Identity of extended one-forms for independent field, log-scale and area variations. -/
theorem one_form (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (d : Data)
    (piL dℓ dR : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    piL * dℓ + (∫ x in 0..2*π, (normalize ε L R d).p x * dQ R dR d.g w x) -
        energyAt ε R (normalize ε L R d) (log L) * dR -
        dCounter ε L (mean d.g) dℓ (mean w) =
      shifted ε L (mean d.g) piL * dℓ + p₀ ε L d * mean w +
        (∫ x in 0..2*π, (center (normalize ε L R d)).p x *
          dQ R dR (center d).g (fun y => w y - mean w) x) -
        hamiltonian ε R (center (normalize ε L R d)) (p₀ ε L d) (log L) * dR := by
  rw [energy_split ε hL hR, wave_split _ _ _ _ _ hw, hamiltonian_log _ _ hL,
    mean_pairing hR, mean_energy hε hL hR, p₀_eq, dCounter, shifted]
  ring

#print axioms counter
#print axioms dCounter
#print axioms shifted
#print axioms hamiltonian
#print axioms hamiltonian_log
#print axioms counter_rate
#print axioms dQ
#print axioms mean_dQ
#print axioms pairing_split
#print axioms wave_split
#print axioms one_form

end ADM.Gowdy.ArealMix
