import Formal.ClockDensityDistance

/-!
The number of frequency terms is polynomial in the chosen order.
Exponential decay for any missed neighborhood eventually beats that
count. The order depends only on dimension and requested accuracy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Filter Topology

theorem order (d : ℕ) {δ : ℝ} (p : 0 < δ) (b : δ ≤ 1) :
    ∃ n : ℕ, ((2*n:ℕ)+1:ℝ)^d * (1-δ^2/4)^n < 1 := by
  let q := 1-δ^2/4
  have u : 0 ≤ q := by unfold q; nlinarith
  have v : q < 1 := by unfold q; nlinarith
  have e := (tendsto_pow_const_mul_const_pow_of_lt_one d u v).const_mul ((3:ℝ)^d)
  rw [mul_zero] at e
  obtain ⟨n,m,l⟩ := ((e.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop 1)).exists
  change (3:ℝ)^d * (n^d * q^n) < 1 at m
  rw [← mul_assoc,← mul_pow] at m
  have z : (1:ℝ) ≤ n := by exact_mod_cast l
  push_cast
  refine ⟨n,lt_of_le_of_lt ?_ m⟩
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg u n)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

end ClockNetwork.Density
