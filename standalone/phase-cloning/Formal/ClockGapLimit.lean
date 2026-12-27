import Formal.ClockGap
import Formal.ClockScaling

/-!
The exact leading asymptotic of the variational gap. This limit
holds for any sequence of finite output alphabets and local policies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token



open Real Filter Topology

theorem sine_limit :
    Tendsto (fun n : ℕ => (n:ℝ) * sin (π/n)) atTop (𝓝 π) := by
  have x : Tendsto (fun n : ℕ => π / (n:ℝ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [mul_one_div] using tendsto_one_div_atTop_nhds_zero_nat.const_mul π
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_ne_zero pi_pos.ne' (by exact_mod_cast hn.ne')
  have s := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simp only [zero_add,sin_zero,sub_zero,smul_eq_mul,cos_zero] at s
  have a := (s.comp x).const_mul π
  rw [mul_one] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  have p := Real.pi_pos
  field_simp

theorem base_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * baseRate n) atTop (𝓝 (4*π^2)) := by
  refine ((sine_limit.pow 2).const_mul 4).congr' (Eventually.of_forall fun n => ?_)
  unfold baseRate; ring

theorem correction_limit :
    Tendsto (fun n : ℕ => (n:ℝ) * baseRate n) atTop (𝓝 0) := by
  have h := base_limit.mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem volume_limit :
    Tendsto (fun n : ℕ => multiplicity n / (n:ℝ)^2) atTop (𝓝 (1/2)) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat
  have k := (((tendsto_const_nhds (x := (1:ℝ))).sub h).add
    ((h.pow 2).const_mul 2)).div_const 2
  simp only [sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have v := choose_two n
  rw [multiplicity,show (n.choose 2:ℝ) = n * ((n:ℝ)-1) / 2 by linarith]
  field_simp

theorem upper_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^4 * upper n) atTop (𝓝 (8*π^2)) := by
  have h := base_limit.div volume_limit (by norm_num)
  rw [show 4*π^2/(1/2)=8*π^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have q := multiplicity_pos n
  rw [Pi.div_apply,upper]
  field_simp

theorem lower_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^4 * lower n) atTop (𝓝 (8*π^2)) := by
  have h := upper_limit.div ((tendsto_const_nhds (x:=(1:ℝ))).add correction_limit) (by norm_num)
  rw [add_zero,div_one] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [Pi.div_apply,mul_div_assoc]; rfl

theorem gap_limit {N : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)]
    (growth : Tendsto N atTop atTop) {B : ℕ → Type} [∀ k, Fintype (B k)]
    (f : ∀ k, Policy (graph (N k)) (B k)) :
    Tendsto (fun k => (N k:ℝ)^4 * gap (f k)) atTop (𝓝 (8*π^2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (lower_limit.comp growth)
    (upper_limit.comp growth) (fun k => ?_) (fun k => ?_)
  · exact mul_le_mul_of_nonneg_left (two_sided (f k)).1 (by positivity)
  exact mul_le_mul_of_nonneg_left (two_sided (f k)).2 (by positivity)

end ClockNetwork.Circle
