import Formal.ClockSquare

/-!
Refining the tick size. Keep a fixed total phase budget and take an
increasing number of ticks. The relative phase becomes a continuous
trajectory indexed by the limiting fraction of a turn.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands

open Complex Filter Topology

def step (ω : ℝ) (n : ℕ) := Complex.exp (ω * I / (n:ℂ))

theorem step_unit (ω : ℝ) (n : ℕ) : normSq (step ω n) = 1 := by
  rw [step,normSq_eq_norm_sq,mul_div_right_comm,← Complex.ofReal_natCast,
    ← Complex.ofReal_div,norm_exp_ofReal_mul_I,one_pow]

theorem finer {d : ℕ → ℕ} {u : ℝ} (ω : ℝ)
    (h : Tendsto (fun n => (d n:ℝ) / n) atTop (𝓝 u)) :
    Tendsto (fun n => (step ω n)^(d n)) atTop (𝓝 (Complex.exp (u * (ω * I)))) := by
  refine (Complex.continuous_exp.continuousAt.tendsto.comp
    (h.ofReal.mul_const (ω * I))).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,step,← exp_nat_mul,Complex.ofReal_div,Complex.ofReal_natCast]
  ring_nf

theorem chord_limit {c : ℂ} (p : c ≠ 0) :
    Tendsto (fun n : ℕ => n * (Complex.exp (c/n) - 1)) atTop (𝓝 c) := by
  have t : Tendsto (fun n : ℕ => c/(n:ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [ofReal_div,ofReal_one,ofReal_zero,ofReal_natCast,mul_one_div,
        mul_zero] using (tendsto_one_div_atTop_nhds_zero_nat.ofReal.const_mul c)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_ne_zero p (by exact_mod_cast hn.ne')
  have d := ((hasDerivAt_exp 0).tendsto_slope_zero.comp t).const_mul c
  rw [exp_zero,mul_one] at d
  refine d.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,zero_add,smul_eq_mul,inv_div]
  field_simp

theorem sweep_limit {c : ℂ} (p : c ≠ 0) :
    Tendsto (fun n : ℕ => sweep n (Complex.exp (c/n)) / n) atTop
      (𝓝 ((Complex.exp c - 1)/c)) := by
  have k := (tendsto_const_nhds (x:=Complex.exp c - 1)).div (chord_limit p) p
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0, (chord_limit p).eventually_ne p] with n hn h
  have a : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Pi.div_apply,div_eq_div_iff h a]
  change (_ - 1) * (n:ℂ) = _ * ((n:ℂ) * (_ - 1))
  rw [mul_comm (n:ℂ),← mul_assoc,sweep,geom_sum_mul,← exp_nat_mul,mul_div_cancel₀ _ a]

theorem rim_small (ω : ℝ) :
    Tendsto (fun n : ℕ => rim n (step ω n) / (n:ℂ)^2) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [norm_div,norm_pow,norm_natCast]
  refine (div_le_div_of_nonneg_right (rim_bound (step_unit ω n) n) (sq_nonneg _)).trans_eq ?_
  have a : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem coarse_limit {ω : ℝ} (p : ω ≠ 0) :
    Tendsto (fun n => residual n (step ω n)) atTop
      (𝓝 (↑(normSq ((Complex.exp (ω * I) - 1)/(ω * I))):ℂ)) := by
  have h := sweep_limit (c := ω * I) (mul_ne_zero (by exact_mod_cast p) I_ne_zero)
  have a := (Complex.continuous_normSq.continuousAt.tendsto.comp h).ofReal
  have b := (tendsto_one_div_atTop_nhds_zero_nat.ofReal.pow 2).const_mul 2
  have d := Circle.volume_limit.ofReal.const_mul 2
  simp only [ofReal_div,ofReal_natCast,ofReal_pow,ofReal_zero,ofReal_one,ofReal_ofNat,
    zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at b d
  rw [show (2:ℂ)*(1/2) = 1 by norm_num] at d
  have k := ((a.add b).sub (rim_small ω)).div d one_ne_zero
  rw [add_zero,sub_zero,div_one] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have m : (Circle.multiplicity n:ℂ) ≠ 0 := by exact_mod_cast (Circle.multiplicity_pos n).ne'
  rw [sweep_identity (step_unit ω n),Pi.div_apply,Function.comp_apply]
  simp only [normSq_eq_norm_sq,norm_div,norm_natCast,div_pow,ofReal_div,ofReal_pow,ofReal_natCast,step]
  field_simp

end ClockNetwork.Hands
