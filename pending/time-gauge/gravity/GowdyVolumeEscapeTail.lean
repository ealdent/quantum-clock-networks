import GowdyVolumeEscapeBand

/-! # Unbounded momenta via the second moment or only a tail estimate -/
noncomputable section
namespace ADM.Gowdy.VolumeEscape
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier)
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z w : Kin E} {R c : ℝ} {a b l r t D : ℝ}
open VolumeCurrent
variable (A : Model E)

theorem below_continuous (t c : ℝ) : Continuous (fun x : Kin E => below A x t c) :=
  (((left c).continuous.comp (slice A t).continuous).norm.pow 2)

theorem moment_residence (hab : a ≤ b) (hlr : l ≤ r) (hD : 0 ≤ D) (hc : Floor A a b D)
    (hw : TimesK x w) :
    (b-a) * (D * (below A x b r - below A x a l)) ≤ (r-l) * ‖w‖^2 := by
  have h₁ := (below_continuous A b r).continuousAt.tendsto.comp (cut_tendsto x)
  have h₂ := (below_continuous A a l).continuousAt.tendsto.comp (cut_tendsto x)
  refine le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul (h₁.sub h₂)))
    (tendsto_const_nhds.mul ((cut_tendsto w).norm.pow 2)) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  exact residence A hab hlr hD hc hR (cut_band R x) (cut_times R hw) (cut_band R w)

omit [CompleteSpace E] in
theorem cut_le (R : ℝ) (x : Kin E) : ‖cut R x‖ ≤ ‖x‖ := ArealWindow.event_le _ _

theorem amp_le (t c : ℝ) (x : Kin E) : ‖left c (slice A t x)‖ ≤ ‖x‖ :=
  (ArealWindow.event_le _ _).trans_eq (LinearIsometryEquiv.norm_map _ _)

theorem below_difference {y : Kin E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (t c : ℝ) :
    |below A x t c - below A y t c| ≤ 2 * ‖x-y‖ := by
  have hd' := abs_norm_sub_norm_le (left c (slice A t x)) (left c (slice A t y))
  rw [← map_sub,← map_sub] at hd'
  unfold below
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hp := (amp_le A t c x).trans hx
  have hq := (amp_le A t c y).trans hy
  exact mul_le_mul (by linarith) (hd'.trans (amp_le A t c (x-y))) (abs_nonneg _) (by norm_num)

theorem tail_residence (hab : a < b) (hlr : l ≤ r) (hD : 0 < D) (hc : Floor A a b D)
    (hR : 0 ≤ R) (hx : ‖x‖ ≤ 1) :
    below A x b r - below A x a l ≤
      4 * ‖x - cut R x‖ + (r-l)*R^2 / ((b-a)*D) := by
  have hy := (cut_le R x).trans hx
  have ht := band_residence A hab.le hlr hD.le hc hR (cut_band R x)
  have hm : below A (cut R x) b r - below A (cut R x) a l ≤ (r-l)*R^2 / ((b-a)*D) := by
    apply (le_div_iff₀ (mul_pos (sub_pos.mpr hab) hD)).mpr
    rw [mul_comm _ ((b-a)*D),mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hR (norm_nonneg _)) (mul_le_of_le_one_right hR hy) 2)
      (sub_nonneg.mpr hlr))
  linarith only [hm,(abs_le.mp (below_difference A hx hy b r)).2,
    (abs_le.mp (below_difference A hx hy a l)).1]

#print axioms below_continuous
#print axioms moment_residence
#print axioms cut_le
#print axioms amp_le
#print axioms below_difference
#print axioms tail_residence

end ADM.Gowdy.VolumeEscape
