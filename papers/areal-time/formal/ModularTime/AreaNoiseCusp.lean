import ModularTime.AreaNoiseBalance

/-! A uniform finite error bound for the two-thirds power law in the
critical price. The bound includes zero speed. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.PhaseNoise
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {z u B b : ℝ}

theorem short_root (hz : 0 ≤ z) (hu : 0 ≤ u) (hB : B ∈ Icc (0:ℝ) (1/8))
    (he : u^3=3*π*B^2) (hs : 11*z^3 ≤ 16*u^3)
    (hr : |z^3-u^3| ≤ 5/16*(z^4+π*B^4)) : |z-u| ≤ 2*u^2 := by
  have hl : z ≤ 2*u := by
    apply (pow_le_pow_iff_left₀ hz (by positivity) (show 3 ≠ 0 by decide)).mp
    linarith only [hs,pow_nonneg hu 3]
  rcases hu.eq_or_lt with e|h
  · have hez := le_antisymm (show z ≤ 0 by linarith only [hl,e]) hz
    simp [hez,← e]
  have ht : B^2 ≤ u := by
    apply (pow_le_pow_iff_left₀ (sq_nonneg _) hu (show 3 ≠ 0 by decide)).mp
    rw [he]
    have hb : B ≤ 1 := by linarith only [hB.2]
    have h₁ := pow_le_of_le_one (sq_nonneg B)
      (pow_le_one₀ hB.1 hb) (show 3 ≠ 0 by decide)
    nlinarith only [h₁,mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg B),sq_nonneg B]
  have h₁ := mul_le_mul_of_nonneg_left ht (pow_nonneg hu 3)
  have h₂ := mul_le_mul_of_nonneg_right he.ge (sq_nonneg B)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hl 2) (sq_nonneg z)
  have hp : 0 < z^2+z*u+u^2 := by positivity
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,show (z-u)*(z^2+z*u+u^2)=z^3-u^3 by ring,
    abs_of_pos hp]
  apply hr.trans
  linarith only [h₁,h₂,h₃,mul_nonneg (sq_nonneg u) (sq_nonneg z),
    mul_nonneg hz (pow_nonneg hu 3),pow_nonneg hu 4]

def width (B : ℝ) := (3*π*B^2)^((↑(3:ℕ) : ℝ)⁻¹)

theorem width_cube (B : ℝ) : (width B)^3=3*π*B^2 :=
  Real.rpow_inv_natCast_pow (by positivity) (by decide)

theorem cusp (hb : b ∈ Icc (0:ℝ) π) (hB : B ∈ Icc (0:ℝ) (1/8))
    (h : response b = cos B) : |4*b-(4*π-4*width B)| ≤ 8*width B^2 := by
  have hz := short_scale hb hB h
  have hr := short_cubic hz hB (balance h)
  have hu : 0 ≤ width B := by unfold width; positivity
  have hl := short_root hz.1 hu hB (width_cube B)
    (by rw [width_cube]; exact hr.1) (by rw [width_cube]; exact hr.2)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hl).1,(abs_le.mp hl).2]

end ModularTime.Gowdy.HistoryReader.PhaseNoise
