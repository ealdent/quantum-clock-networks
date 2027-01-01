import SliceHardyRateBand

/-! # Positive-frequency clocks with uniform relative rate control -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Shift Pair
open scoped Topology ContDiff InnerProductSpace BoundedContinuousFunction
open Quantum.TorusAtlas (Atlas)
open Quantum.Motion (Launch)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {s c a T ε p t r : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

variable {ξ : H} {δ : ℝ}

/-- For a fixed input and relative tolerance, one threshold works for all launches
whose central interval supports that input. -/
theorem packet_rate_uniform (hn : ‖ξ‖ = 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {s c a T ε p : ℝ} {u : Atlas s c} {j : Fin 5}
      {γ : ℝ → Quantum.TorusAtlas.State} (q : Launch u a j p T ε γ),
      Supported (Family.center T) ξ → ∀ r t : ℝ, |r| ≤ T/4 → |t| ≤ T/4 → r ≤ t →
      (1-δ) * Quantum.Motion.Readout.speed u a j p * (t-r) ≤
       Family.probability q (embed (packet n ξ)) t - Family.probability q (embed (packet n ξ)) r := by
  filter_upwards [(rateLoss_limit ξ).eventually (gt_mem_nhds hδ)] with n he
  intro s c a T ε p u j γ q hξ r t hr ht hrt
  have hv := Quantum.Motion.Readout.speed_pos (Signal.radius_pos q) q.clock
  exact (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_right (sub_le_sub_left he.le 1) hv.le)
     (sub_nonneg.mpr hrt)).trans (packet_rate_finite q n hn hξ hr ht hrt)

variable (q : Launch u a j p T ε γ)

theorem packet_rate_loss (hn : ‖ξ‖ = 1) (hξ : Supported (Family.center T) ξ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ r t : ℝ, |r| ≤ T/4 → |t| ≤ T/4 → r ≤ t →
       (1-δ) * Quantum.Motion.Readout.speed u a j p * (t-r) ≤
        Family.probability q (embed (packet n ξ)) t - Family.probability q (embed (packet n ξ)) r := by
  filter_upwards [packet_rate_uniform hn hδ] with n h
  exact h q hξ

theorem packet_rate (hn : ‖ξ‖ = 1) (hξ : Supported (Family.center T) ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ r t : ℝ, |r| ≤ T/4 → |t| ≤ T/4 → r ≤ t →
       Quantum.Motion.Readout.speed u a j p / 2 * (t-r) ≤
        Family.probability q (embed (packet n ξ)) t - Family.probability q (embed (packet n ξ)) r := by
  filter_upwards [packet_rate_loss q hn hξ (show (0:ℝ)<1/2 by norm_num)] with n h r t hr ht hrt
  linarith only [h r t hr ht hrt]

/-- A single normalized vector in the positive-frequency Hilbert space works
for every ordered pair of readings on the inner window. -/
theorem exists_rate (hδ : 0 < δ) :
    ∃ ψ : Space, ‖ψ‖ = 1 ∧ ∀ r t : ℝ, |r| ≤ T/4 → |t| ≤ T/4 → r ≤ t →
       (1-δ) * Quantum.Motion.Readout.speed u a j p * (t-r) ≤
        Family.probability q (embed ψ) t - Family.probability q (embed ψ) r := by
  obtain ⟨ξ,hn,hξ⟩ := Shift.exists_localized (show -(T/8) < T/8 by linarith [q.duration])
  obtain ⟨n,h⟩ := (packet_rate_loss q hn hξ hδ).exists
  exact ⟨packet n ξ,packet_unit n ξ,h⟩

/-- A single positive finite frequency interval works for all readings and all
launches admitting the same supported reference preparation. -/
theorem exists_band_uniform (hn : ‖ξ‖ = 1) (hδ : 0 < δ) :
    ∃ (N : ℕ) (ψ : Space), ‖ψ‖ = 1 ∧ InBand N ψ ∧
      ∀ {s c a T ε p : ℝ} {u : Atlas s c} {j : Fin 5}
        {γ : ℝ → Quantum.TorusAtlas.State} (q : Launch u a j p T ε γ),
        Supported (Family.center T) ξ → ∀ r t : ℝ, |r| ≤ T/4 → |t| ≤ T/4 → r ≤ t →
        (1-δ) * Quantum.Motion.Readout.speed u a j p * (t-r) ≤
          Family.probability q (embed ψ) t - Family.probability q (embed ψ) r := by
  have h := div_pos hδ rateFactor_pos
  obtain ⟨N,ψ,hψ,hb,hm⟩ := exists_band hn h
  refine ⟨N,ψ,hψ,hb,?_⟩
  intro s c a T ε p u j γ q hξ r t hr ht hrt
  have he := (Complex.abs_re_le_norm _).trans ((hm _ _ (shear_sub_ae q r t)).trans
    (mul_le_mul_of_nonneg_left (shear_increment q r t) h.le))
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ rateFactor_pos.ne',
    abs_of_nonneg (sub_nonneg.mpr hrt)] at he
  have hi := Family.probability_rate q hn hξ hr ht hrt
  simp only [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re] at he
  simp only [Family.probability_eq,add_sub_add_left_eq_sub] at hi ⊢
  linarith only [hi,(abs_le.mp he).1]

theorem exists_band_rate (hδ : 0 < δ) :
    ∃ (N : ℕ) (ψ : Space), ‖ψ‖ = 1 ∧ (∀ τ : ℝ, InBand N (flow τ ψ)) ∧
      ∀ r t : ℝ, |r| ≤ T/4 → |t| ≤ T/4 → r ≤ t →
       (1-δ) * Quantum.Motion.Readout.speed u a j p * (t-r) ≤
        Family.probability q (embed ψ) t - Family.probability q (embed ψ) r := by
  obtain ⟨ξ,hn,hξ⟩ := Shift.exists_localized (show -(T/8) < T/8 by linarith [q.duration])
  obtain ⟨N,ψ,hψ,hb,hrate⟩ := exists_band_uniform hn hδ
  exact ⟨N,ψ,hψ,hb.flow,hrate q hξ⟩

#print axioms exists_band_uniform
#print axioms exists_band_rate
#print axioms packet_rate_uniform
#print axioms packet_rate_loss
#print axioms packet_rate
#print axioms exists_rate

end ADM.Slice.Hardy
