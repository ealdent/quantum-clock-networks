import GowdyVolumeUVBase

/-! # Frequencies and the partial harmonic phase -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def omega (k : ℝ) (n : ℕ) : ℝ := 8*Real.pi*((n:ℝ)+1)/k
def delta (a b : ℝ) : ℝ := (Real.exp (-a) - Real.exp (-b))/(32*Real.pi)
def «partial» (m : ℕ) : ℝ := ∑ n ∈ Finset.range m, 1/((n:ℝ)+1)

variable {k : ℝ}

theorem omega_ne (hk : k ≠ 0) (n : ℕ) : omega k n ≠ 0 :=
  div_ne_zero (by positivity) hk

theorem theta_omega (hk : k ≠ 0) (a b : ℝ) (n : ℕ) :
    theta (omega k n) a b = k * (delta a b * (1/((n:ℝ)+1))) := by
  rw [theta, omega, delta]
  field_simp
  ring

#print axioms omega
#print axioms delta
#print axioms «partial»
#print axioms omega_ne
#print axioms theta_omega

end ADM.Gowdy.VolumeUV
