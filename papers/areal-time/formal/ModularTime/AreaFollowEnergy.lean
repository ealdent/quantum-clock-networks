import ModularTime.AreaFollowClock
import ModularTime.AreaFollowPrices

/-! A Hamiltonian bound suffices for the universal residual coefficient
π/32. Only the occupied doublets in the tested band need be charged.
The time t is the largest physical area in the log window. -/
noncomputable section
namespace ModularTime.Gowdy.Follow
open Real Set Filter Topology MeasureTheory
set_option maxHeartbeats 1550000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def pairPrice (t U u : ℝ) (j : ℕ) :=
  2*√((j+1:ℝ)^2+(1/(2*(t*exp (u-U))))^2)

theorem price_floor {t U u : ℝ} (ht : 0 < t) (hu : u ≤ U) (j : ℕ) :
    1 ≤ t * pairPrice t U u j := by
  have he : 0 < t*exp (u-U) := by positivity
  have h := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ((j:ℝ)+1))
    (a:=(1/(2*(t*exp (u-U))))^2))
  rw [Real.sqrt_sq (by positivity)] at h
  have hh := mul_le_of_le_one_right ht.le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hu))
  calc
    1 = t*(2*(1/(2*t))) := by field_simp
    _ ≤ t*(2*(1/(2*(t*exp (u-U))))) := by
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) ht.le

namespace Clock
variable {J N : ℕ} {t U : ℝ}

def hamiltonian (F : Clock H J N t U) (u : ℝ) :=
  ∑ j ∈ kept J N, pairPrice t U u j * F.n u j

theorem charge (F : Clock H J N t U) (ht : 0 < t) (hu : 0 ≤ U)
    (hi : IntervalIntegrable F.hamiltonian volume 0 U) :
    F.energy ≤ t*(∫ u in (0:ℝ)..U, F.hamiltonian u) := by
  unfold energy action
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hu ((F.density.norm.pow 2).intervalIntegrable _ _)
    (hi.const_mul t)
  intro u h
  have hn j (hj : j ∈ kept J N) := (sq_nonneg _).trans (F.exc u h j hj)
  rw [norm_eq_abs,sq_abs,bandRoot,Real.sq_sqrt (Finset.sum_nonneg hn),hamiltonian,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (hn j hj) (price_floor ht h.2 j)

end Clock

theorem hamiltonian_floor {J N : ℕ → ℕ} {t : ℕ → ℝ} {U E : ℝ}
    (F : ∀ n, Clock H (J n) (N n) (t n) U) (hu : 0 ≤ U)
    (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0)) (hj : ∀ n, J n ≤ N n)
    (hl : Tendsto (fun n => (J n:ℝ)*t n) atTop (𝓝 0))
    (hn : Tendsto (fun n => (N n:ℝ)*t n) atTop atTop)
    (hc : Tendsto (fun n => √(t n)*((N n:ℝ)*t n)) atTop (𝓝 0))
    (hi : ∀ n, IntervalIntegrable (F n).hamiltonian volume 0 U)
    (he : ∀ n, (∫ u in (0:ℝ)..U, (F n).hamiltonian u) ≤ E) :
    ∀ r < π/32, ∀ᶠ n in atTop, r < t n*(F n).defect := by
  have hb := ht.mul_const E
  rw [zero_mul] at hb
  have hh := clock_floor F hu hp ht hj hl hn hc (fun n =>
    ((F n).charge (hp n) hu (hi n)).trans (mul_le_mul_of_nonneg_left (he n) (hp n).le)) hb
  simpa only [factor,Real.sqrt_zero,add_zero,Real.sqrt_one,sub_zero,one_pow,mul_one] using hh

end ModularTime.Gowdy.Follow
