import ModularTime.AreaOrientCount

/-! Explicit inverse count bound and exclusion of a second orientation at
the least ceiling. The last step uses the angular momentum inequality. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Orientation
open Real Set MeasureTheory Filter Topology Level
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {C s a y z : ℝ}

theorem required {n : ℕ} (hn : 2 ≤ n) (hp : 4*π ≤ C)
    (h : n*arcsin (4*π/C) ≤ π) : 4*(n:ℝ) ≤ 4*π/sin (π/n) ∧ 4*π/sin (π/n) ≤ C := by
  have hc : 0 < C := by linarith only [hp,pi_pos]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith only [hn']
  have hs : π/(n:ℝ) ≤ π/2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hn'
  have ht : 0 < π/(n:ℝ) := by positivity
  have hu : 0 < sin (π/(n:ℝ)) := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  constructor
  · rw [le_div_iff₀ hu]
    have hl := (lt_div_iff₀ hn₀).mp (sin_lt ht)
    linarith only [hl]
  rw [div_le_iff₀ hu,mul_comm C,← div_le_iff₀ hc]
  exact (arcsin_le_iff_le_sin (arc_mem hc (by rwa [abs_of_pos (by positivity : 0 < 4*π)]))
    ⟨by linarith [pi_pos],hs⟩).mp ((le_div_iff₀ hn₀).mpr (by linarith only [h]))

def AtEdge (a y z s : ℝ) : Prop :=
  a+y+2*√(a*y-z^2) ≤ 2*a ∧
    a*(cos s)^2+y*(sin s)^2-2*z*sin s*cos s=a

theorem strict_y (he : AtEdge a y z s) (hz : z^2 < a^2) : y < a := by
  have h₁ : y ≤ a := by linarith only [he.1,sqrt_nonneg (a*y-z^2)]
  rcases h₁.eq_or_lt with h|h
  · subst y
    have ht : 0 < √(a*a-z^2) := sqrt_pos.mpr (by linarith only [hz])
    linarith only [he.1,ht]
  exact h

theorem sign_test (he : AtEdge a y z s) (hz : z^2 < a^2) (hs : sin s ≠ 0) :
    z*(sin s*cos s) < 0 := by
  have hh := mul_lt_mul_of_pos_right (strict_y he hz) (sq_pos_of_ne_zero hs)
  have h₁ := congrArg (fun t => a*t) (sin_sq_add_cos_sq s)
  linarith only [he.2,hh,h₁]

theorem unique {y' z' : ℝ} (he : AtEdge a y z s) (he' : AtEdge a y' z' s)
    (hz : z^2 < a^2) (hz' : z'^2 < a^2) (hp : 0 < z) (hn : z' < 0) :
    sin s = 0 := by
  by_contra hs
  have ha := neg_of_mul_neg_right (sign_test he hz hs) hp.le
  exact (sign_test he' hz' hs).not_ge (mul_nonneg_of_nonpos_of_nonpos hn.le ha.le)

end ModularTime.Gowdy.HistoryReader.Orientation
