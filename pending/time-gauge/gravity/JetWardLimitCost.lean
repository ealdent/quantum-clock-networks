import JetWardLimitSpatial

/-! # Two distinct fourth-order costs, and a test for a proposed shift -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1400000

namespace Stage
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Stage E)

theorem target (f g h : R) (v : E) :
    ‖v‖ * (‖v‖ - (‖v - A.signal f g h‖ + ‖A.nest f g h‖)) ≤
      ‖A.H h v‖ * ‖A.bracket f g A.seed‖ := by
  have he : ⟪v,v⟫_ℝ = ⟪v,v - A.signal f g h⟫_ℝ + ⟪v,A.signal f g h⟫_ℝ := by
    rw [← inner_add_right,sub_add_cancel]
  have hm := (le_abs_self _).trans (A.matrix f g h v)
  have hd := (le_abs_self _).trans (abs_real_inner_le_norm v (v - A.signal f g h))
  rw [real_inner_self_eq_norm_sq] at he
  nlinarith only [he,hd,hm]

end Stage

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E}

namespace Collapse
variable (hc : Collapse A) (f g h : R) {v : ∀ n, E n}
include hc

/-- A vector-accurate target has to pay in the graph norm of the third
smear itself. This does not assume an a priori upper bound on the target. -/
theorem target_cost (herr : Fades (fun n => v n - (A n).signal f g h))
    {γ η : ℝ} (he : 0 < η) (hd : η < γ) (hw : ∀ᶠ n in atTop, γ ≤ ‖v n‖) :
    ∀ᶠ n in atTop, γ * (γ-η) ≤ ‖(A n).H h (v n)‖ * ‖(A n).bracket f g (A n).seed‖ := by
  have ht : Tendsto (fun n => ‖v n - (A n).signal f g h‖ + ‖(A n).nest f g h‖)
      atTop (𝓝 0) := by
    simpa only [zero_add] using (show Tendsto _ _ _ from herr).add
      (show Tendsto _ _ _ from hc.nested f g h)
  filter_upwards [hw,ht.eventually (gt_mem_nhds he)] with n hn hu
  exact (mul_le_mul hn (sub_le_sub hn (le_of_lt hu)) (sub_nonneg.mpr hd.le)
    (norm_nonneg _)).trans ((A n).target f g h _)

theorem target_blowup (herr : Fades (fun n => v n - (A n).signal f g h))
    {γ : ℝ} (hg : 0 < γ) (hw : ∀ᶠ n in atTop, γ ≤ ‖v n‖) :
    Tendsto (fun n => ‖(A n).H h (v n)‖) atTop atTop := by
  have ht : Tendsto (fun n => ‖(A n).bracket f g (A n).seed‖) atTop (𝓝 0) := hc.seed f g
  refine tendsto_atTop.2 fun b => ?_
  have ht' := ht.const_mul b
  rw [mul_zero] at ht'
  have hp : 0 < γ * (γ - γ/2) := mul_pos hg (sub_pos.mpr (half_lt_self hg))
  filter_upwards [hc.target_cost f g h herr (half_pos hg) (half_lt_self hg) hw,
    ht'.eventually (gt_mem_nhds hp)] with n hlo hhi
  exact (lt_of_mul_lt_mul_right (lt_of_lt_of_le hhi hlo) (norm_nonneg _)).le

theorem target_fades (herr : Fades (fun n => v n - (A n).signal f g h))
    (hh : Capped (fun n => (A n).H h (v n))) : Fades v := by
  obtain ⟨B,hb,hB⟩ := hh
  have ht : Tendsto (fun n => ‖(A n).bracket f g (A n).seed‖) atTop (𝓝 0) := hc.seed f g
  have hu : Tendsto (fun n => ‖v n - (A n).signal f g h‖ + ‖(A n).nest f g h‖)
      atTop (𝓝 0) := by
    simpa only [zero_add] using (show Tendsto _ _ _ from herr).add
      (show Tendsto _ _ _ from hc.nested f g h)
  have hsq : Tendsto (fun n => Real.sqrt (B * ‖(A n).bracket f g (A n).seed‖))
      atTop (𝓝 0) := by simpa only [mul_zero,Real.sqrt_zero] using (ht.const_mul B).sqrt
  have hu' := hu.add hsq
  rw [zero_add] at hu'
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hu'
  have he := ((A n).target f g h (v n)).trans
    (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))
  have hs := Real.sq_sqrt (mul_nonneg hb (norm_nonneg ((A n).bracket f g (A n).seed)))
  have hp := Real.sqrt_nonneg (B * ‖(A n).bracket f g (A n).seed‖)
  by_contra! hn
  have ht' : Real.sqrt (B * ‖(A n).bracket f g (A n).seed‖) < ‖v n‖ := by
    linarith [norm_nonneg (v n - (A n).signal f g h),norm_nonneg ((A n).nest f g h)]
  have hd : Real.sqrt (B * ‖(A n).bracket f g (A n).seed‖) <
      ‖v n‖ - (‖v n - (A n).signal f g h‖ + ‖(A n).nest f g h‖) := by linarith
  nlinarith only [he,hs,mul_le_mul_of_nonneg_right ht'.le hp,
    mul_lt_mul_of_pos_left hd (hp.trans_lt ht')]

theorem second_fourth {γ : ℝ} (hg : 0 < γ)
    (hw : ∀ᶠ n in atTop, γ ≤ ‖(A n).signal f g h‖) :
    Tendsto (fun n => ‖(A n).H h ((A n).signal f g h)‖) atTop atTop :=
  hc.target_blowup f g h (by simp [Fades]) hg hw

#print axioms target_blowup
#print axioms target_fades
#print axioms second_fourth
end Collapse
end ADM.Quantum.JetWard.Regulated
