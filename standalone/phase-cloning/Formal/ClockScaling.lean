import Formal.ClockRoute
import Formal.ClockInternal

/-!
Macroscopic distances in growing rings. We state the limits for the
closed forms and then for actual sites, including all failure outcomes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token



open Filter Topology

def laneRate (n d : ℕ) : ℝ := ((n+1-d).choose 3 : ℝ) / casesCount n

def density (z : ℝ) : ℝ := 1 - z + 2*z^2

theorem density_pos (z : ℝ) : 0 < density z := by
  unfold density; nlinarith [sq_nonneg (z-1/4)]

theorem scaled (n d : ℕ) (p : 0 < n) :
    fraction n d = (1 - 3*((d:ℝ)/n)*(1-(d:ℝ)/n) - (1/(n:ℝ))^2) /
      (3*density (1/n)) := by
  have k : (0:ℝ) < n := by exact_mod_cast p
  rw [fraction,div_eq_div_iff (mul_pos (by norm_num) (denom_pos n)).ne'
    (mul_pos (by norm_num) (density_pos _)).ne',density]
  field_simp

theorem scaled_lane (n d : ℕ) (p : 0 < n) (q : d ≤ n) :
    laneRate n d = ((1-(d:ℝ)/n)^3 - (1-(d:ℝ)/n)*(1/(n:ℝ))^2) /
      (3*density (1/n)) := by
  have k : (0:ℝ) < n := by exact_mod_cast p
  have m : (0:ℝ) < casesCount n := by linarith [mul_pos k (denom_pos n),cases_real n]
  have a := choose_three (n-d)
  rw [Nat.cast_sub q] at a
  rw [laneRate,show n+1-d = n-d+1 from by omega,
    div_eq_div_iff m.ne' (mul_pos (by norm_num) (density_pos _)).ne',density]
  field_simp
  rw [show (casesCount n : ℝ) = (n:ℝ) * (n^2 - n + 2) / 2 by linarith [cases_real n],
    show ((n-d+1).choose 3 : ℝ) = (((n:ℝ)-d)^3 - ((n:ℝ)-d))/6 by linarith]
  ring

theorem rate_limit {N d : ℕ → ℕ} {u : ℝ} (growth : Tendsto N atTop atTop)
    (ratio : Tendsto (fun k => (d k:ℝ) / N k) atTop (𝓝 u))
    (small : ∀ᶠ k in atTop, d k ≤ N k) :
    Tendsto (fun k => fraction (N k) (d k)) atTop (𝓝 ((1-3*u*(1-u))/3)) ∧
    Tendsto (fun k => laneRate (N k) (d k)) atTop (𝓝 ((1-u)^3/3)) := by
  have h : Tendsto (fun k => 1/(N k:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp growth
  have t : Tendsto (fun k => (3:ℝ)*density (1/N k)) atTop (𝓝 3) := by
    simpa only [density,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,mul_one]
      using (((tendsto_const_nhds (x := (1:ℝ))).sub h).add ((h.pow 2).const_mul 2)).const_mul 3
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub ratio
  have h2 := (tendsto_const_nhds (x := (1:ℝ))).sub ((ratio.const_mul 3).mul h1)
  have large := growth.eventually (eventually_gt_atTop 0)
  constructor
  · have e := (h2.sub (h.pow 2)).div t (by norm_num)
    rw [zero_pow (by decide : 2 ≠ 0),sub_zero] at e
    refine e.congr' ?_
    filter_upwards [large] with k hk using (scaled _ _ hk).symm
  have e := ((h1.pow 3).sub (h1.mul (h.pow 2))).div t (by norm_num)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at e
  refine e.congr' ?_
  filter_upwards [large,small] with k hk sk using (scaled_lane _ _ hk sk).symm

theorem mid_min (u : ℝ) : 1/12 ≤ (1-3*u*(1-u))/3 := by
  nlinarith [sq_nonneg (2*u-1)]

theorem short_min {u : ℝ} (h : u ≤ 1/2) : 1/24 ≤ (1-u)^3/3 := by
  have p : (1/2:ℝ)^3 ≤ (1-u)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  linarith

variable {N : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)]

theorem macroscopic (growth : Tendsto N atTop atTop)
    (i j : (k : ℕ) → ZMod (N k)) (e : ∀ k, i k ≠ j k)
    (f : ∀ k, Policy (graph (N k)) Bool)
    {u : ℝ} (ratio : Tendsto (fun k => (pos (i k) (j k):ℝ) / N k) atTop (𝓝 u)) :
    Tendsto (fun k => signal (i k) (j k) true - signal (i k) (j k) false)
      atTop (𝓝 ((1-3*u*(1-u))/3)) ∧
    Tendsto (fun k => Carrier.success (lane (i k) (j k)) (f k)) atTop (𝓝 ((1-u)^3/3)) := by
  have a := rate_limit growth ratio (Eventually.of_forall fun k => (pos_lt (i k) (j k)).le)
  simp only [signal_formula (e _),dark_signal (e _),sub_zero,delivery_sum _ (e _)]
  exact a

end ClockNetwork.Circle
