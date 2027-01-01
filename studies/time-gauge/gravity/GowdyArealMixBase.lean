import GowdyArealMass
import GowdyArealReductionEvolution

/-! # Centering normalized areal data

Centering commutes with the linear normalization. All nonconstant
oscillator labels are unchanged. The energy splits into orthogonal
contributions, including the normalized homogeneous mode.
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

theorem mean_normalize (ε L R : ℝ) (d : Data) :
    mean (normalize ε L R d).g = Q R (mean d.g) ∧
    mean (normalize ε L R d).p = P ε L R (mean d.g) (mean d.p) := by
  simp only [ArealReduction.normalize, Q, P, mean, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add (d.p1.continuous.intervalIntegrable _ _)
    ((d.g2.continuous.div_const 2).intervalIntegrable _ _), intervalIntegral.integral_div]
  constructor <;> ring

theorem center_normalize (ε L R : ℝ) (d : Data) :
    center (normalize ε L R d) = normalize ε L R (center d) := by
  obtain ⟨hg, hp⟩ := mean_normalize ε L R d
  apply Data.ext
  · intro x
    change Q R (d.g x) - mean (normalize ε L R d).g = Q R (d.g x - mean d.g)
    rw [hg, Q, Q, Q, mul_sub]
  intro x
  change P ε L R (d.g x) (d.p x) - mean (normalize ε L R d).p =
    P ε L R (d.g x - mean d.g) (d.p x - mean d.p)
  rw [hp]
  unfold P
  ring

theorem coordinates_center {u : ℝ → ℝ} (hu : Continuous u) :
    coordinates (fun x => u x - mean u) = coordinates u := by
  have he (θ : ℕ → ℝ) : fourier θ (fun x => u x - mean u) = fourier θ u := by
    funext i
    have hc : Continuous (test θ i) := by unfold test Back.harmonic; fun_prop
    have hz : (∫ x in 0..2*π, test θ i x) = 0 :=
      Back.harmonic_integral (Nat.succ_pos i) (θ i) _
    simp only [Cauchy.fourier, mul_sub]
    rw [intervalIntegral.integral_sub ((hc.mul hu).intervalIntegrable _ _)
      ((hc.mul continuous_const).intervalIntegrable _ _), intervalIntegral.integral_mul_const,
      hz, zero_mul, sub_zero]
  simp only [coordinates, he]

theorem oscillators_center (d : Data) : oscillators (center d) = oscillators d := by
  funext i
  simp only [oscillators, center, coordinates_center d.g2.continuous,
    coordinates_center d.p1.continuous]

theorem normalized_oscillators_center (ε L R : ℝ) (d : Data) :
    oscillators (normalize ε L R (center d)) = oscillators (normalize ε L R d) := by
  rw [← center_normalize, oscillators_center]

theorem kinetic_split (d : Data) :
    (∫ x in 0..2*π, kinetic d x) =
      (∫ x in 0..2*π, kinetic (center d) x) + 2*π * (mean d.p)^2 := by
  have h := (d.g2.continuous_deriv (by norm_num)).pow 2
  unfold kinetic
  simp_rw [center_deriv]
  rw [intervalIntegral.integral_add ((d.p1.continuous.pow 2).intervalIntegrable _ _)
    (h.intervalIntegrable _ _),
    intervalIntegral.integral_add (((center d).p1.continuous.pow 2).intervalIntegrable _ _)
      (h.intervalIntegrable _ _), ArealMass.square_split d, totalP_eq]
  ring

theorem square_split (d : Data) :
    (∫ x in 0..2*π, square d x) =
      (∫ x in 0..2*π, square (center d) x) + 2*π * (mean d.g)^2 := by
  let w : Data := ⟨d.g, d.g, d.g2, d.g2.of_le (by norm_num)⟩
  have he := ArealMass.square_split w
  rw [totalP_eq, mul_assoc, ← sq] at he
  exact he

theorem energy_center (ε : ℝ) (hL : 0 < L) (hR : 0 < R) (d : Data) :
    energyAt ε R d (log L) = energyAt ε R (center d) (log L) +
      2*π*ε * ArealCanonical.energy L R (mean d.g) (mean d.p) 0 := by
  rw [energyAt, energyAt, kinetic_split d, square_split d, exp_log hL, ArealCanonical.energy]
  field_simp
  ring

theorem energy_split (ε : ℝ) (hL : 0 < L) (hR : 0 < R) (d : Data) :
    energyAt ε R (normalize ε L R d) (log L) =
      energyAt ε R (center (normalize ε L R d)) (log L) +
      2*π*ε * ArealCanonical.energy L R (Q R (mean d.g))
        (P ε L R (mean d.g) (mean d.p)) 0 := by
  rw [energy_center ε hL hR _, (mean_normalize ε L R d).1, (mean_normalize ε L R d).2]

#print axioms mean_normalize
#print axioms center_normalize
#print axioms coordinates_center
#print axioms oscillators_center
#print axioms normalized_oscillators_center
#print axioms kinetic_split
#print axioms square_split
#print axioms energy_center
#print axioms energy_split

end ADM.Gowdy.ArealMix
