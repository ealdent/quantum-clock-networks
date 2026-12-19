import Formal.ClockToleranceCertificate

/-!
The first part of the frontier moves in the direction
of the score until the far probability vanishes. Work
with a squared radius so the norm budget enters linearly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

def size (n : ℝ) := disk (n+2) n
def denom (n : ℝ) := cap n (n+2) n
def kink (n : ℝ) := size n / denom n ^ 2
def scale (n q : ℝ) := Real.sqrt (q / size n)

variable {n q : ℝ} (h : 0 < n)
include h
theorem size_pos : 0 < size n := by unfold size disk;positivity
theorem denom_pos : 0 < denom n := by unfold denom cap;positivity
theorem interior : 0 < kink n ∧ kink n < 1 := by
  have f := size_pos h
  have g := denom_pos h
  unfold kink
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  unfold size disk denom cap
  have e : (n+2+(2*n+1)*n)^2 - ((n+2)^2+n^2) =
      n*(4*n^3+8*n^2+10*n+4) := by ring
  exact sub_pos.mp (e.symm ▸ (by positivity : 0 < n*(4*n^3+8*n^2+10*n+4)))

theorem cost_radius (k : 0 ≤ q) :
    disk (scale n q*(n+2)) (scale n q*n) = q := by
  rw [show disk (scale n q*(n+2)) (scale n q*n) = scale n q ^ 2 * size n by unfold size disk;ring,
    scale,Real.sq_sqrt (div_nonneg k (size_pos h).le),div_mul_cancel₀ _ (size_pos h).ne']

theorem cap_radius (k : q ≤ kink n) :
    cap n (scale n q*(n+2)) (scale n q*n) ≤ 1 := by
  rw [show cap n (scale n q*(n+2)) (scale n q*n) = scale n q * denom n by unfold denom cap;ring]
  have f := size_pos h
  have g := denom_pos h
  rw [← le_div_iff₀ g,scale,Real.sqrt_le_iff]
  refine ⟨by positivity,(div_le_iff₀ f).mpr ?_⟩
  rw [div_pow,one_pow,one_div,inv_mul_eq_div]
  exact k

end ClockNetwork.Tolerance
