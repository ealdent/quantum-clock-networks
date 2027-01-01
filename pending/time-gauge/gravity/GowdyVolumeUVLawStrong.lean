import GowdyVolumeUVLawBase

/-! # Strong convergence of sections to moving targets

Truncating the squared norm of the sum gives a lower bound with an
integrable majorant. The parallelogram identity turns it into strong
convergence when the outgoing packet has at most the target's total mass.
No pointwise bound on the outgoing packet is required. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVLaw
open MeasureTheory Filter History ArealEnergy ArealWindow ArealFourier
open scoped Topology InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 230000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem norm_sq_of_fibre {y : Kin E} {f : Weyl.H}
    (hy : ∀ᵐ k : ℝ, ‖y k‖ = ‖f k‖) : ‖y‖^2 = ‖f‖^2 := by
  rw [← integral_norm_sq, ← integral_norm_sq f]
  exact integral_congr_ae (hy.mono fun k hk => congrArg (fun x : ℝ => x^2) hk)

theorem strong_of_fibre {Y Z : ℕ → Kin E} {f : Weyl.H}
    (hZ : ∀ n, ∀ᵐ k : ℝ, ‖Z n k‖ = ‖f k‖)
    (hY : ∀ n, ‖Y n‖^2 ≤ ‖f‖^2)
    (h : ∀ᵐ k : ℝ, Tendsto (fun n => ‖Y n k - Z n k‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖Y n - Z n‖) atTop (𝓝 0) := by
  let S n := Y n + Z n
  let b (k : ℝ) := 4 * ‖f k‖^2
  let F (n : ℕ) (k : ℝ) := min (‖S n k‖^2) (b k)
  have hb : Integrable b := (integrable_norm_sq f).const_mul 4
  have hF (n : ℕ) : Integrable (F n) := (integrable_norm_sq (S n)).inf hb
  have hlim : Tendsto (fun n => ∫ k : ℝ, F n k) atTop (𝓝 (∫ k : ℝ, b k)) := by
    refine tendsto_integral_of_dominated_convergence b (fun n => (hF n).1) hb ?_ ?_
    · intro n
      exact ae_of_all _ fun k => by
        have hb0 : 0 ≤ b k := by unfold b; positivity
        unfold F
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hb0)]
        exact min_le_right _ _
    · filter_upwards [h, ae_all_iff.mpr hZ,
        ae_all_iff.mpr fun n => Lp.coeFn_add (Y n) (Z n)] with k hk hz ha
      have hs : Tendsto (fun n => ‖S n k‖) atTop (𝓝 (2 * ‖f k‖)) := by
        apply tendsto_iff_norm_sub_tendsto_zero.mpr
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hk
        have he := abs_norm_sub_norm_le (Y n k + Z n k) ((2 : ℝ) • Z n k)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), hz,
          two_smul, add_sub_add_right_eq_sub] at he
        unfold S
        rw [ha, Pi.add_apply, Real.norm_eq_abs]
        exact he
      have hsq : Tendsto (fun n => ‖S n k‖^2) atTop (𝓝 (b k)) := by
        rw [show b k = (2 * ‖f k‖)^2 by unfold b; ring]
        exact hs.pow 2
      simpa only [min_self] using hsq.min (tendsto_const_nhds (x := b k))
  have hbint : (∫ k : ℝ, b k) = 4 * ‖f‖^2 := by
    unfold b
    rw [integral_const_mul, integral_norm_sq]
  rw [hbint] at hlim
  have hgap := (tendsto_const_nhds (x := 4 * ‖f‖^2)).sub hlim
  rw [sub_self] at hgap
  have hsq : Tendsto (fun n => ‖Y n - Z n‖^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hgap
    have hm : (∫ k : ℝ, F n k) ≤ ‖Y n + Z n‖^2 := by
      rw [← integral_norm_sq]
      exact integral_mono (hF n) (integrable_norm_sq (S n)) (fun k => min_le_left _ _)
    have hp := parallelogram_law_with_norm ℂ (Y n) (Z n)
    simp only [← sq, norm_sq_of_fibre (hZ n)] at hp
    linarith only [hp, hm, hY n]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

#print axioms norm_sq_of_fibre
#print axioms strong_of_fibre

end ADM.Gowdy.VolumeUVLaw
