import Formal.ClockUnresolved
import Formal.ClockGapLimit

/-!
At any fixed nontrivial phase step, forgetting the clock readings
erases the two-qubit fringe in the large-ring limit. The explicit
bound records the dependence on the size of that step.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands

open scoped ComplexConjugate
open Circle Filter Topology
variable {z : ℂ}

theorem unit_norm (h : Complex.normSq z = 1) : ‖z‖ = 1 := by
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg z]

theorem column (h : Complex.normSq z = 1) (k b : ℕ) :
    ‖(z-1) * (∑ i : Fin k, oscillate z i.val b)‖ ≤ 2 := by
  simp only [oscillate,← sum_mul,← mul_assoc]
  rw [Fin.sum_univ_eq_sum_range (fun i => z^i),mul_geom_sum,norm_mul,
    RCLike.norm_conj,norm_pow,unit_norm h,one_pow,mul_one]
  have e := norm_sub_le (z^k) 1
  rw [norm_pow,unit_norm h,one_pow,norm_one] at e
  exact e.trans (by norm_num)

theorem contrast_bound (h : Complex.normSq z = 1) (n : ℕ) :
    ‖(z-1) * residual n z‖ ≤ (2 + (n:ℝ)*2) / Circle.multiplicity n := by
  rw [residual,← mul_div_assoc,norm_div,Complex.norm_real,Real.norm_of_nonneg (multiplicity_pos n).le]
  apply div_le_div_of_nonneg_right _ (multiplicity_pos n).le
  rw [mul_add,mul_one,Fintype.sum_sigma,mul_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have a := norm_sub_le z 1
    rwa [unit_norm h,norm_one,one_add_one_eq_two] at a
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) fun i _ => column h (i:Fin n).val (n-1-i.val))

theorem envelope_zero :
    Tendsto (fun n : ℕ => (2 + (n:ℝ)*2) / Circle.multiplicity n) atTop (𝓝 0) := by
  have e := tendsto_one_div_atTop_nhds_zero_nat
  have x := (((e.pow 2).const_mul 2).add (e.mul_const 2)).div volume_limit (by norm_num)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,zero_add,zero_div] at x
  refine x.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have a : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have b := multiplicity_pos n
  rw [Pi.div_apply]; field_simp

theorem contrast_zero (h : Complex.normSq z = 1) (d : z ≠ 1) :
    Tendsto (fun n => residual n z) atTop (𝓝 0) := by
  have x : Tendsto (fun n => (z-1) * residual n z) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds envelope_zero
      (fun _ => norm_nonneg _) (contrast_bound h)
  have y := x.div_const (z-1)
  simp_rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr d),zero_div] at y
  exact y

end ClockNetwork.Hands
