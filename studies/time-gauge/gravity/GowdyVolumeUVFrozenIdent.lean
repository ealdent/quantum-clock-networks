import GowdyVolumeUVFrozenBase

/-! # Projection and spectral identities for the frozen spinor -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rho_sq (g : ℝ) : rho g ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)

theorem rho_ge (g : ℝ) : 1 ≤ rho g := by
  have : 0 ≤ rho g := Real.sqrt_nonneg _
  nlinarith only [rho_sq g,sq_nonneg g,this]

theorem rho_pos (g : ℝ) : 0 < rho g := lt_of_lt_of_le zero_lt_one (rho_ge g)

theorem tau_sq (g : ℝ) : tau g ^ 2 - rho g ^ 2 = g^4 / 4 := by
  rw [rho_sq,tau]; ring

theorem d_sq (g : ℝ) : d g ^ 2 = e g * (1 + e g) := by
  have hr := rho_pos g
  rw [d,e]
  field_simp
  nlinarith only [tau_sq g]

theorem gap_d (g : ℝ) : gap g * d g = g/4 := by
  have hr := rho_pos g
  by_cases hg : g = 0
  · simp [hg,gap,d]
  rw [gap,d]
  field_simp

theorem gap_e (g : ℝ) : gap g * e g = slow g := by
  have hr := rho_pos g
  rw [gap,e,slow]
  field_simp

theorem slow_gap (g : ℝ) : 2*slow g + gap g = g⁻¹ + g/2 := by
  by_cases hg : g = 0
  · simp [hg,gap,slow]
  rw [slow,gap,tau]
  field_simp
  ring

theorem slow_d (g : ℝ) : slow g * d g = (g/4)*e g := by
  rw [← gap_e,← gap_d]; ring

theorem slow_e (g : ℝ) : slow g * (1 + e g) = (g/4)*d g := by
  rw [← gap_e,← gap_d,mul_assoc,mul_assoc,← pow_two,d_sq]

#print axioms rho_sq
#print axioms rho_ge
#print axioms rho_pos
#print axioms tau_sq
#print axioms d_sq
#print axioms gap_d
#print axioms gap_e
#print axioms slow_gap
#print axioms slow_d
#print axioms slow_e

end ADM.Gowdy.VolumeUV.Frozen
