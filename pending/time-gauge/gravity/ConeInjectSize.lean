import ConeHilbert

/-! # L² control of local spatial averages on bounded intervals -/
noncomputable section
namespace ADM.Cone.KG.Observe.Smooth
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff InnerProductSpace
set_option maxHeartbeats 900000
variable {κ v h : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

def size (h : ℝ) (f : Field) (p : ℝ × ℝ) : ℝ :=
  ∫ r in (0:ℝ)..1, ‖f (p.1,p.2+h*r)‖

theorem size_nn (h : ℝ) (f : Field) (p : ℝ × ℝ) : 0 ≤ size h f p :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _

theorem size_cont (h : ℝ) (hf : Continuous f) : Continuous (size h f) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) r => ‖f (p.1,p.2+h*r)‖) _ continuous_const
  exact (hf.comp ((continuous_fst.fst).prodMk
    (continuous_fst.snd.add (continuous_const.mul continuous_snd)))).norm

private theorem cauchy {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ}
    (hf : Continuous F) (hg : Continuous G) (h₁ : ∀ x, 0 ≤ F x) (h₂ : ∀ x, 0 ≤ G x) :
    (∫ x in a..b, F x * G x) ≤ Real.sqrt (∫ x in a..b, F x^2) *
      Real.sqrt (∫ x in a..b, G x^2) := by
  have hm (u : ℝ → ℝ) (hu : Continuous u) :
      MemLp u (ENNReal.ofReal 2) (volume.restrict (Ioc a b)) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr
      ((hu.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have e := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ h₁) (ae_of_all _ h₂) (hm _ hf) (hm _ hg)
  simpa only [intervalIntegral.integral_of_le hab, Real.rpow_two, Real.sqrt_eq_rpow] using e

private theorem size_sq (h : ℝ) (hf : Continuous f) (t x : ℝ) :
    size h f (t,x) ^ 2 ≤ ∫ r in (0:ℝ)..1, ‖f (t,x+h*r)‖^2 := by
  have hc : Continuous (fun r : ℝ => ‖f (t,x+h*r)‖) :=
    (hf.comp (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)))).norm
  have e := cauchy zero_le_one hc (continuous_const (y := (1:ℝ)))
    (fun _ => norm_nonneg _) (fun _ => zero_le_one)
  simp only [mul_one, one_pow, intervalIntegral.integral_const, sub_zero, one_smul,
    Real.sqrt_one] at e
  exact (Real.le_sqrt (size_nn h f (t,x))
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)).mp e

private theorem average_le {a b C : ℝ} {F : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hc : Continuous (Function.uncurry F)) (hle : ∀ r, (∫ x in a..b, F r x) ≤ C) :
    (∫ x in a..b, ∫ r in (0:ℝ)..1, F r x) ≤ C := by
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ι (0:ℝ) 1)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    have hint : IntegrableOn (Function.uncurry F)
        (uIcc (0:ℝ) 1 ×ˢ Icc a b) (volume.prod volume) :=
      hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_Icc)
    exact hint.mono_set (Set.prod_mono uIoc_subset_uIcc Ioc_subset_Icc_self)
  have e := intervalIntegral_integral_swap (f := F) hi
  have hr : Continuous (fun r => ∫ x in a..b, F r x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc continuous_const
  have hle' : (∫ r in (0:ℝ)..1, ∫ x in a..b, F r x) ≤ ∫ _ in (0:ℝ)..1, C :=
    intervalIntegral.integral_mono_on zero_le_one (hr.intervalIntegrable _ _)
      intervalIntegrable_const fun r _ => hle r
  simp_rw [intervalIntegral.integral_of_le hab] at hle' ⊢
  rw [← e]
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using hle'

private theorem reverse_cont {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F)) :
    Continuous (fun x => ∫ r in (0:ℝ)..1, F r x) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x r => F r x) (hc.comp (show Continuous (@Prod.swap ℝ ℝ) from continuous_swap)) continuous_const

private theorem size_base (h t : ℝ) (hf : Continuous f)
    (hint : Integrable (fun x : ℝ => ‖f (t,x)‖^2)) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, size h f (t,x)^2) ≤ ∫ x : ℝ, ‖f (t,x)‖^2 := by
  let F := fun (r x : ℝ) => ‖f (t,x+h*r)‖^2
  have hc : Continuous (Function.uncurry F) :=
    (hf.comp (continuous_const.prodMk
      (continuous_snd.add (continuous_const.mul continuous_fst)))).norm.pow 2
  have hs : Continuous (fun x => size h f (t,x)^2) :=
    ((size_cont h hf).comp (continuous_const.prodMk continuous_id)).pow 2
  have ht : Continuous (fun x => ∫ r in (0:ℝ)..1, F r x) :=
    reverse_cont hc
  apply (intervalIntegral.integral_mono_on hab (hs.intervalIntegrable a b)
    (ht.intervalIntegrable a b) (fun x _ => size_sq h hf t x)).trans
  apply average_le hab hc
  intro r
  unfold F
  rw [intervalIntegral.integral_comp_add_right (fun x => ‖f (t,x)‖^2) (h*r),
    intervalIntegral.integral_of_le (add_le_add_right hab _)]
  exact setIntegral_le_integral hint (ae_of_all _ fun _ => sq_nonneg _)

theorem size_l2 (h t : ℝ) (f : State v U κ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, size h f.1 (t,x)^2) ≤ ‖position t f‖^2 := by
  rw [position_norm_sq]
  exact size_base h t f.2.1.smooth.continuous (square_integrable f.2.1 t) hab

theorem pair_bound {a b C : ℝ} (hab : a ≤ b) (hc : 0 ≤ C)
    (h t s : ℝ) (f g : State v U κ) {F : ℝ → ℂ}
    (he : ∀ x ∈ Icc a b, ‖F x‖ ≤ C * (size h f.1 (t,x) * size h g.1 (s,x))) :
    ‖∫ x in a..b, F x‖ ≤ C * (‖position t f‖ * ‖position s g‖) := by
  have hf : Continuous (fun x => size h f.1 (t,x)) :=
    (size_cont h f.2.1.smooth.continuous).comp (continuous_const.prodMk continuous_id)
  have hg : Continuous (fun x => size h g.1 (s,x)) :=
    (size_cont h g.2.1.smooth.continuous).comp (continuous_const.prodMk continuous_id)
  apply (intervalIntegral.norm_integral_le_of_norm_le hab
    (ae_of_all _ fun x hx => he x (Ioc_subset_Icc_self hx))
    ((continuous_const.mul (hf.mul hg)).intervalIntegrable a b)).trans
  rw [intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hc
  apply (cauchy hab hf hg (fun _ => size_nn _ _ _) (fun _ => size_nn _ _ _)).trans
  exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, size_l2 h t f hab⟩)
    (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, size_l2 h s g hab⟩)
    (Real.sqrt_nonneg _) (norm_nonneg _)

#print axioms size_l2
#print axioms pair_bound
end ADM.Cone.KG.Observe.Smooth
