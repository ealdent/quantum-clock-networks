import ConeFront
import ConeUnique

/-! # A local estimate in terms of integrated initial amplitude

On a characteristic square, subtract the two direct signals.
The remaining term is bounded by a constant times the L¹ mass
in that square. The constant is independent of the profile. -/
noncomputable section
namespace ADM.Cone.KG.Sign
open MeasureTheory Set Filter
open scoped Interval
set_option maxHeartbeats 1000000

def weight (g : ℝ → ℂ) (a b : ℝ) := ∫ x in a..b, ‖g x‖

def direct (g : ℝ → ℂ) : Field := fun p => (g p.1 + g p.2) / 2

variable {g : ℝ → ℂ} {a b x y M L R : ℝ} {P : Field}

theorem weight_nonneg (g : ℝ → ℂ) (hab : a ≤ b) : 0 ≤ weight g a b :=
  intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _)

theorem weight_pos (hg : Continuous g) (hab : a < b) (ha : 0 < ‖g a‖) :
    0 < weight g a b := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0 : ℝ)) hab continuousOn_const hg.norm.continuousOn
    (fun x _ => norm_nonneg _) ⟨a,left_mem_Icc.mpr hab.le,ha⟩
  simpa only [intervalIntegral.integral_zero] using h

theorem integral_control {f : ℝ → ℂ} (hg : Continuous g)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (h : ∀ t ∈ Icc a b, ‖f t‖ ≤ M*‖g t‖ + L) :
    ‖∫ t in y..x, f t‖ ≤ M * weight g a b + L * (b-a) := by
  let H := fun t => M * ‖g t‖ + L
  have hc : Continuous H := (continuous_const.mul hg.norm).add continuous_const
  have he : (∫ t in a..b, H t) = M * weight g a b + L * (b-a) := by
    unfold H weight
    rw [intervalIntegral.integral_add ((continuous_const.mul hg.norm).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm (b-a)]
  rw [← he, ← intervalIntegral.norm_integral_min_max]
  have hi : Icc (min y x) (max y x) ⊆ Icc a b := uIcc_subset_Icc hy hx
  refine le_trans ?_ (intervalIntegral.integral_mono_interval
    (le_min hy.1 hx.1) min_le_max (max_le hy.2 hx.2)
    (Eventually.of_forall fun t => show 0 ≤ H t from add_nonneg
      (mul_nonneg hM (norm_nonneg _)) hL) (hc.intervalIntegrable _ _))
  exact intervalIntegral.norm_integral_le_of_norm_le min_le_max
    (Eventually.of_forall fun t ht => h t (hi (Ioc_subset_Icc_self ht))) (hc.intervalIntegrable _ _)

theorem direct_cont (hg : Continuous g) : Continuous (direct g) :=
  ((hg.comp continuous_fst).add (hg.comp continuous_snd)).div_const 2

theorem triangle_direct (hg : Continuous g) (hM : 0 ≤ M) (hpM : Bound a b M P)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖triangle (P * direct g) (x,y)‖ ≤ 2 * M * (b-a) * weight g a b := by
  have hab := hx.1.trans hx.2
  have hw := weight_nonneg g hab
  have hr (r : ℝ) (hr : r ∈ Icc a b) :
      ‖∫ s in y..r, (P * direct g) (r,s)‖ ≤ M*(b-a)*‖g r‖ + M*weight g a b := by
    have h : ∀ s ∈ Icc a b, ‖(P * direct g) (r,s)‖ ≤ M*‖g s‖ + M*‖g r‖ := by
      intro s hs
      rw [Pi.mul_apply, norm_mul, direct, norm_div, show ‖(2:ℂ)‖ = 2 by norm_num]
      have hl : ‖g r + g s‖ / 2 ≤ ‖g s‖ + ‖g r‖ := by
        linarith [norm_add_le (g r) (g s), norm_nonneg (g r), norm_nonneg (g s)]
      exact (mul_le_mul (hpM r hr s hs) hl (by positivity) hM).trans_eq (by ring)
    exact (integral_control hg hM (by positivity) hr hy h).trans_eq (by ring)
  exact (integral_control hg (mul_nonneg hM (sub_nonneg.mpr hab))
    (mul_nonneg hM hw) hx hy hr).trans_eq (by ring)

/-- The correction is itself the solution of an integral equation. -/
theorem correction (v : ℝ) (c : ℂ) (hp : Continuous P) (hg : ContDiff ℝ 2 g) :
    series P (data v g (fun r => c*g r)) - direct g =
      series P (data v 0 (fun r => c*g r) - triangle (P * direct g)) := by
  let h := fun r => c*g r
  have hh : ContDiff ℝ 1 h := contDiff_const.mul (hg.of_le (by norm_num))
  have hd := (data_c2 v hg hh).continuous
  have hd0 := (data_c2 v (g := 0) contDiff_const hh).continuous
  have hs := series_cont hp hd
  have hc := direct_cont hg.continuous
  refine ADM.Cone.unique hp (hd0.sub (triangle_cont (hp.mul hc))) (hs.sub hc) ?_
  rintro ⟨x,y⟩
  rw [mul_sub, triangle_sub (F := P * series P (data v g h)) (G := P * direct g)
    (hp.mul hs) (hp.mul hc), Pi.sub_apply, Pi.sub_apply,
    fixed hp hd]
  simp only [data, direct, Pi.zero_apply, add_zero, zero_div, zero_add]
  abel

theorem uniform_correction (v : ℝ) (c : ℂ) (hp : Continuous P)
    (hg : ContDiff ℝ 2 g) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ a, Bound a (a+R) M P →
      Bound a (a+R) (K * weight g a (a+R))
        (series P (data v g (fun r => c*g r)) - direct g) := by
  let A : ℂ := 1/(2*(v:ℂ))
  obtain ⟨K,hK,hk⟩ := Front.relative_bound R (‖A‖ * ‖c‖ + 2*M*R) hM
  refine ⟨K+1, by positivity, fun a hpM => ?_⟩
  have hw := weight_nonneg g (le_add_of_nonneg_right (a := a) hR)
  rw [correction v c hp hg]
  have hd : Bound a (a+R) ((‖A‖*‖c‖+2*M*R) * weight g a (a+R))
      (data v 0 (fun r => c*g r) - triangle (P * direct g)) := by
    intro x hx y hy
    have h := integral_control (f := fun r => c*g r) hg.continuous (norm_nonneg c)
      le_rfl hx hy (fun t _ => by rw [norm_mul, add_zero])
    rw [zero_mul, add_zero] at h
    have ht := triangle_direct hg.continuous hM hpM hx hy
    rw [add_sub_cancel_left] at ht
    rw [Pi.sub_apply]
    have hc : ‖data v 0 (fun r => c*g r) (x,y)‖ ≤ ‖A‖*(‖c‖ * weight g a (a+R)) := by
      simp only [data, Pi.zero_apply, add_zero, zero_div, zero_add, norm_mul]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    exact (norm_sub_le _ _).trans ((add_le_add hc ht).trans_eq (by ring))
  intro x hx y hy
  exact (hk a _ P _ hw hpM hd x hx y hy).trans
    (mul_le_mul_of_nonneg_right (by linarith) hw)

#print axioms uniform_correction
#print axioms weight_pos
#print axioms integral_control
#print axioms triangle_direct
#print axioms correction
end ADM.Cone.KG.Sign
