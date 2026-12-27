import Formal.ClockUniversalStable

/-!
A symmetric guessing rule has a probability for
the correct pair and one for each of the two possible
nonzero Hamming distances. Put n = d − 1.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

structure Scheme (n : ℝ) where
  hit : ℝ
  near : ℝ
  far : ℝ
  hit_nn : 0 ≤ hit
  near_nn : 0 ≤ near
  far_nn : 0 ≤ far
  total : hit + 2*n*near + n^2*far = 1

variable {n : ℝ}
def width (n : ℝ) := (n+1)^2
def direction (n x y : ℝ) := (n+2)*x+n*y
def cap (n x y : ℝ) := x+(2*n+1)*y
def disk (x y : ℝ) := x^2+y^2

namespace Scheme
variable (v : Scheme n)
def x := v.hit-v.near
def y := v.near-v.far
def cost := disk v.x v.y

theorem objective : width n * v.hit = 1 + n*direction n v.x v.y := by
  unfold x y width direction
  linear_combination v.total

theorem offset : width n * v.far = 1-cap n v.x v.y := by
  unfold x y width cap
  linear_combination v.total

theorem feasible : cap n v.x v.y ≤ 1 := by
  exact sub_nonneg.mp (v.offset ▸ mul_nonneg (sq_nonneg _) v.far_nn)

theorem max_hit (h : 0 ≤ n) : v.hit ≤ 1 := by
  rw [← v.total]
  have := v.near_nn
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2*n*v.near)).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) v.far_nn))
end Scheme

theorem width_pos (h : 0 < n) : 0 < width n := by unfold width;positivity
theorem directed {u v : Scheme n} (h : 0 < n)
    (b : direction n u.x u.y ≤ direction n v.x v.y) : u.hit ≤ v.hit := by
  apply le_of_mul_le_mul_left _ (width_pos h)
  rw [u.objective,v.objective]
  gcongr

end ClockNetwork.Tolerance
