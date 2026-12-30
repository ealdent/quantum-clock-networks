import ModularTime.GowMetric

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
/-- Twice the uncentered second moments of one scaled oscillator.
The cross entry is symmetrized. No Gaussian assumption. -/
structure Moments (h : ℝ) where
  P : ℝ → ℝ
  Q : ℝ → ℝ
  R : ℝ → ℝ
  hp : 0 < h
  pos : ∀ z : ℝ, 0 < z → 0 < P z
  heis : ∀ z : ℝ, 0 < z → 1+(R z)^2 ≤ P z*Q z
  dp : ∀ z : ℝ, 0 < z → HasDerivAt P (2*R z/h) z
  dq : ∀ z : ℝ, 0 < z → HasDerivAt Q (-2*q h z*R z/h) z
  dr : ∀ z : ℝ, 0 < z → HasDerivAt R ((Q z-q h z*P z)/h) z

namespace Moments
variable (m : Moments h) {z : ℝ}

def load (z : ℝ) := rate h z*m.P z+m.Q z/rate h z
def excess (z : ℝ) := m.load z-2
def fixed (z : ℝ) := m.load z-correction h z*m.R z

theorem cross (p : 0 < z) : 4+4*(m.R z)^2 ≤ (m.load z)^2 := by
  have i := m.heis z p
  have r := rate_pos h z
  have j : rate h z*m.P z*(m.Q z/rate h z)=m.P z*m.Q z := by field_simp
  unfold load
  nlinarith only [i,j,sq_nonneg (rate h z*m.P z-m.Q z/rate h z)]

theorem nonnegative (p : 0 < z) : 0 ≤ m.excess z := by
  have j := m.pos z p
  have k : 0 < m.Q z := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) (m.heis z p)) j.le
  have r := rate_pos h z
  have a : 0 < m.load z := by unfold load; positivity
  unfold excess
  nlinarith [m.cross p,sq_nonneg (m.R z)]

theorem load_deriv (p : 0 < z) : HasDerivAt m.load
    (correction h z*((m.Q z-q h z*m.P z)/h)) z := by
  have r := rate_pos h z
  have g := m.hp
  convert ((rate_deriv h p).mul (m.dp z p)).add
    ((m.dq z p).div (rate_deriv h p) r.ne') using 1
  rw [← rate_sq,correction]
  field_simp
  ring

theorem fixed_deriv (p : 0 < z) :
    HasDerivAt m.fixed (-slopeW h z*m.R z) z := by
  convert (m.load_deriv p).sub ((correction_deriv h p).mul (m.dr z p)) using 1
  ring

end Moments
end ModularTime.Gowdy

