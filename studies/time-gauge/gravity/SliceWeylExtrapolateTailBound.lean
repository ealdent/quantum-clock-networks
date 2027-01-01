import SliceWeylExtrapolateTail

/-! # Uniform cost of the first uncancelled power -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Reserve
open Finset Filter
open scoped Topology
set_option maxHeartbeats 500000

theorem tilt_abs (L : ℕ) (p : ℝ) : |tilt L p| ≤ |p| := by
  apply le_of_sq_le_sq _ (abs_nonneg p)
  rw [sq_abs,sq_abs]
  have h : 0 ≤ 2 * (L:ℝ) * tilt L p := mul_nonneg (by positivity) (tilt_nonneg L p)
  linarith only [h,tilt_identity L p]

namespace Extrapolation

theorem scale_abs {m i : ℕ} (hi : i ∈ range m) : |scale m i| ≤ 1 := by
  have h : 0 ≤ scale m i := by unfold scale; positivity
  have hn : (1:ℝ) ≤ ((spacing m/(i+1):ℕ):ℝ) := by exact_mod_cast spacing_factor_pos hi
  rw [abs_of_nonneg h]
  exact (le_mul_of_one_le_right h hn).trans_eq (scale_exact hi)

theorem coefficient_abs {m i : ℕ} (hi : i ∈ range m) (j : ℕ) :
    |coefficient m i j| ≤ |2 * (weights m (spacing m) (i+1) : ℝ)| := by
  rw [coefficient,abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (scale_abs hi))

def cost (m : ℕ) := 1 + ∑ i ∈ range m, |2 * (weights m (spacing m) (i+1) : ℝ)|

theorem cost_pos (m : ℕ) : 0 < cost m := by unfold cost; positivity

theorem trivial_bound (m j k R : ℕ) (p : ℝ) :
    |error m j k R p| ≤ cost m * |p|^k := by
  rw [error,cost,add_mul,one_mul,sum_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (tilt_abs R p) _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul,abs_pow]
  exact mul_le_mul (coefficient_abs hi j)
    (pow_le_pow_left₀ (abs_nonneg _) (tilt_abs _ p) _) (by positivity) (abs_nonneg _)

/-- A multiplication by R uses one power of the scale. Once the remaining
tilt exponent is zero, the corresponding discrete moment vanishes exactly. -/
theorem bound (m R : ℕ) (p : ℝ) (n j k : ℕ) (hn : j+n ≤ m+1) (hk : 1 ≤ j+k) :
    |(R:ℝ)^n * error m j k R p| ≤ cost m * |p|^(k+n) := by
  induction n generalizing j k with
  | zero =>
    rw [pow_zero,one_mul,add_zero]
    exact trivial_bound m j k R p
  | succ n ih =>
    cases k with
    | zero =>
      rw [cancel (show 1 ≤ j by omega) (show j ≤ m by omega),mul_zero,abs_zero]
      exact mul_nonneg (cost_pos m).le (by positivity)
    | succ k =>
      have ha := ih (j+1) k (by omega) (by omega)
      have hb := ih (j+1) (k+2) (by omega) (by omega)
      have he : (R:ℝ)^(n+1) * error m j (k+1) R p =
          (p^2 * ((R:ℝ)^n * error m (j+1) k R p) -
            (R:ℝ)^n * error m (j+1) (k+2) R p) / 2 := by
        rw [pow_succ]
        linear_combination ((R:ℝ)^n/2) * error_step m j k R p
      rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_pow]
      refine (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg |p|)) hb).trans ?_
      rw [show k + 1 + (n+1) = k+n+2 by omega,show k+2+n = k+n+2 by omega,
        pow_add |p| (k+n) 2]
      exact le_of_eq (by ring)

end Extrapolation

theorem remnant_bound (m R : ℕ) (p : ℝ) :
    |(R:ℝ)^(m+1) * remnant m R p| ≤
      (1 + ∑ i ∈ range m, |2 * (weights m (spacing m) (i+1) : ℝ)|) * |p|^(m+2) := by
  simpa only [Extrapolation.error,Extrapolation.coefficient,Extrapolation.cost,remnant,
    pow_zero,pow_one,mul_one,show 1+(m+1) = m+2 by omega]
    using Extrapolation.bound m R p (m+1) 0 1 (by omega) (by omega)

theorem remnant_scaled (m : ℕ) {R : ℕ} (hR : 0 < R) {P p : ℝ} (hp : |p| ≤ P) :
    |(R:ℝ)^m * remnant m R p| ≤ Extrapolation.cost m * P^(m+2) / (R:ℝ) := by
  rw [le_div_iff₀ (by positivity : 0 < (R:ℝ))]
  have he : |(R:ℝ)^(m+1) * remnant m R p| = |(R:ℝ)^m * remnant m R p| * (R:ℝ) := by
    rw [pow_succ,mul_right_comm,abs_mul,abs_of_nonneg (Nat.cast_nonneg R : 0 ≤ (R:ℝ))]
  rw [← he]
  exact (remnant_bound m R p).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg p) hp _) (Extrapolation.cost_pos m).le)

theorem remnant_uniform (m : ℕ) (P : ℝ) :
    TendstoUniformlyOn (fun R : ℕ => fun p : ℝ => (R:ℝ)^m * remnant m R p)
      (fun _ => 0) atTop (Set.Icc (-P) P) := by
  have hh : Tendsto (fun R : ℕ => Extrapolation.cost m * P^(m+2) / (R:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [eventually_gt_atTop 0,hh.eventually (gt_mem_nhds he)] with R hR hb p hp
  rw [dist_zero_left,Real.norm_eq_abs]
  exact (remnant_scaled m hR (abs_le.mpr hp)).trans_lt hb

#print axioms tilt_abs
#print axioms Extrapolation.bound
#print axioms remnant_bound
#print axioms remnant_uniform
end ADM.Slice.Tidal.Fock.Reserve
