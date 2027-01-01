import GowdyArealCurve

/-! # Continuous secants of jointly smooth fields

The one-variable mean value theorem controls the quotient jointly in the
base point and the parameter. Symmetry of the second derivative applies
the same estimate to the spatial derivative.
-/
noncomputable section
namespace ADM.Gowdy.ArealCurve
open Cauchy Real Filter Set ArealCharge
open scoped ContDiff Topology ENat
set_option maxHeartbeats 780000
set_option maxRecDepth 2400

variable {d v e : Data}

variable {F G : Field}

private theorem slope_at_zero (hF : ContDiff ℝ ∞ F) (x : ℝ) :
    HasDerivAt (fun t => F (t,x)) (fderiv ℝ F (0,x) (1,0)) 0 :=
  (hF.differentiable (by simp) (0,x)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x))

private theorem first_smooth (hF : ContDiff ℝ ∞ F) (u : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ F z u) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem initial_velocity_smooth (hF : ContDiff ℝ ∞ F) {w : ℝ → ℝ}
    (hw : ∀ x, HasDerivAt (fun t => F (t,x)) (w x) 0) : ContDiff ℝ ∞ w := by
  have he : w = fun x => fderiv ℝ F (0,x) (1,0) :=
    funext fun x => (hw x).unique (slope_at_zero hF x)
  rw [he]
  exact (first_smooth hF (1,0)).comp (contDiff_const.prodMk contDiff_id)

theorem spatial_smooth (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (dx F) := by
  have he : dx F = fun p => fderiv ℝ F p (0,1) := by
    funext p
    exact ((hF.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv
  rw [he]
  exact first_smooth hF (0,1)

private theorem first_tangent (hF : ContDiff ℝ ∞ F) (u : ℝ × ℝ) (x : ℝ) :
    HasDerivAt (fun t => fderiv ℝ F (t,x) u) (fderiv ℝ (fderiv ℝ F) (0,x) (1,0) u) 0 := by
  have hd := ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (0,x)).hasFDerivAt
  have h := (hd.comp_hasDerivAt (0:ℝ) ((hasDerivAt_id' (0:ℝ)).prodMk
    (hasDerivAt_const 0 x))).clm_apply (hasDerivAt_const 0 u)
  rw [map_zero, add_zero] at h
  exact h

private theorem second_tangent (hF : ContDiff ℝ ∞ F) (u : ℝ × ℝ) (x : ℝ) :
    HasDerivAt (fun y => fderiv ℝ F (0,y) u) (fderiv ℝ (fderiv ℝ F) (0,x) (0,1) u) x := by
  have hd := ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (0,x)).hasFDerivAt
  have h := (hd.comp_hasDerivAt x ((hasDerivAt_const x (0:ℝ)).prodMk
    (hasDerivAt_id' x))).clm_apply (hasDerivAt_const x u)
  rw [map_zero, add_zero] at h
  exact h

theorem initial_velocity_dx (hF : ContDiff ℝ ∞ F) {w : ℝ → ℝ}
    (hw : ∀ x, HasDerivAt (fun t => F (t,x)) (w x) 0) (x : ℝ) :
    HasDerivAt (fun t => dx F (t,x)) (deriv w x) 0 := by
  have hw' : w = fun y => fderiv ℝ F (0,y) (1,0) :=
    funext fun y => (hw y).unique (slope_at_zero hF y)
  have hx : (fun t => dx F (t,x)) = fun t => fderiv ℝ F (t,x) (0,1) := by
    funext t
    exact ((hF.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).deriv
  have hs := (hF.contDiffAt (x := (0,x))).isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.mpr le_top) (0,1) (1,0)
  rw [hx, hw', (second_tangent hF (1,0) x).deriv, hs]
  exact first_tangent hF (0,1) x

private theorem sample_slope (f : ℝ → ℝ) (hf : Differentiable ℝ f) (t : ℝ) (ht : t ≠ 0) :
    ∃ c : ℝ, |c| ≤ |t| ∧ (f t - f 0) / t = deriv f c := by
  rcases lt_or_gt_of_ne ht with hl|hl
  · obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f hl
      hf.continuous.continuousOn hf.differentiableOn
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_neg hc.2, abs_of_neg hl]
      exact neg_le_neg hc.1.le
    rw [he, zero_sub, div_neg, ← neg_div, neg_sub]
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f hl
    hf.continuous.continuousOn hf.differentiableOn
  refine ⟨c, ?_, ?_⟩
  · rw [abs_of_pos hc.1, abs_of_pos hl]
    exact hc.2.le
  rw [he, sub_zero]

theorem quotient_continuousAt (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ x, HasDerivAt (fun t => F (t,x)) (G (0,x)) 0)
    (hq : ∀ t, t ≠ 0 → ∀ x, G (t,x) = (F (t,x) - F (0,x)) / t)
    (x : ℝ) : ContinuousAt G (0,x) := by
  let D : Field := fun z => fderiv ℝ F z (1,0)
  have hd (t y : ℝ) : HasDerivAt (fun a => F (a,y)) (D (t,y)) t :=
    (hF.differentiable (by simp) (t,y)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
  have he (t y : ℝ) : ∃ c : ℝ, |c| ≤ |t| ∧ G (t,y) = D (c,y) := by
    by_cases ht : t = 0
    · subst t
      exact ⟨0, le_rfl, (h0 y).unique (hd 0 y)⟩
    obtain ⟨c, hc, h⟩ := sample_slope (fun a => F (a,y))
      (fun s => (hd s y).differentiableAt) t ht
    exact ⟨c, hc, (hq t ht y).trans (h.trans (hd c y).deriv)⟩
  have hc : Continuous D := (first_smooth hF (1,0)).continuous
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (0,x))) ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨t,y⟩ ht
  obtain ⟨c, hct, heq⟩ := he t y
  rw [heq, (h0 x).unique (hd 0 x)]
  refine h (lt_of_le_of_lt ?_ ht)
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_le_max (by simpa only [Real.dist_eq, sub_zero] using hct) le_rfl

#print axioms initial_velocity_smooth
#print axioms spatial_smooth
#print axioms initial_velocity_dx
#print axioms quotient_continuousAt

end ADM.Gowdy.ArealCurve
