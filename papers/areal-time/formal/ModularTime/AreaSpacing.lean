import ModularTime.AreaCritical

/-! Two binary schedules and their exact critical gain constants.
Here h=1/k with k odd. The second frequency is either 2k or 2k². -/
noncomputable section
namespace ModularTime.Gowdy.Pair
open Real Set
set_option maxHeartbeats 900000
variable {x L η h a b : ℝ}

def read (scale h p : ℝ) := scale*(p-1/2)/h^2

theorem wide (hx : x ∈ Icc (0:ℝ) L) (hη : η ∈ Icc (0:ℝ) (1/2))
    (hp : 0 < h) (hh : h ≤ 1)
    (ha : |a-1| ≤ η*h^2) (hb : |b-1| ≤ η*(h^2/2)^2) :
    |read 48 h (avg (freq h x) (freq (h^2/2) x) a b)-x| ≤
      8*η+(remPair L+1+L)*h^2 := by
  have hl : h^2/2 ∈ Icc (0:ℝ) h := ⟨by positivity,by nlinarith⟩
  obtain ⟨u,v⟩ := abs_le.mp (expansion hx hη ⟨hp.le,hh⟩ hl ha hb)
  rw [read,div_sub' (by positivity),abs_div,abs_of_pos (pow_pos hp 2),div_le_iff₀ (pow_pos hp 2)]
  have h1 := mul_le_mul_of_nonneg_right hx.2 (pow_pos hp 4).le
  have h2 := mul_le_mul_of_nonneg_right hη.2 (pow_pos hp 4).le
  have h3 := mul_nonneg hx.1 (pow_pos hp 4).le
  have h4 := mul_nonneg (hx.1.trans hx.2) (pow_pos hp 4).le
  apply abs_le.mpr
  constructor <;> linarith only [u,v,h1,h2,h3,h4]

theorem narrow (hx : x ∈ Icc (0:ℝ) L) (hη : η ∈ Icc (0:ℝ) (1/2))
    (hp : 0 < h) (hh : h ≤ 1)
    (ha : |a-1| ≤ η*h^2) (hb : |b-1| ≤ η*(h/2)^2) :
    |read 64 h (avg (freq h x) (freq (h/2) x) a b)-x| ≤
      40*η/3+(4*remPair L/3)*h^2 := by
  have hl : h/2 ∈ Icc (0:ℝ) h := ⟨by positivity,by linarith⟩
  obtain ⟨u,v⟩ := abs_le.mp (expansion hx hη ⟨hp.le,hh⟩ hl ha hb)
  rw [read,div_sub' (by positivity),abs_div,abs_of_pos (pow_pos hp 2),div_le_iff₀ (pow_pos hp 2)]
  apply abs_le.mpr
  constructor <;> linarith only [u,v]

end ModularTime.Gowdy.Pair
