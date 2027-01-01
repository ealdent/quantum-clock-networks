import GowdyArealHardyBase

/-! # Selecting a time event by a translated comparison vector

For an integrable complex function of L¹ norm one, one of the two signs
of one of its two real components captures an integral of modulus at least
one quarter. A frequency translation becomes a pointwise unit phase in
the time representation, giving exactly this norm for the coefficient. -/

noncomputable section
namespace ADM.Gowdy.ArealHardy
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem sign_bound {g : ℝ → ℝ} (hm : Measurable g) (hi : Integrable g)
    (h : ∀ S : Set ℝ, MeasurableSet S → |∫ q in S, g q| < 1/4) :
    (∫ q, |g q|) < 1/2 := by
  let S := {q | 0 ≤ g q}
  have hs : MeasurableSet S := measurableSet_le measurable_const hm
  have h₁ : (∫ q in S, |g q|) = ∫ q in S, g q :=
    setIntegral_congr_fun hs fun _ hq => abs_of_nonneg hq
  have h₂ : (∫ q in Sᶜ, |g q|) = -(∫ q in Sᶜ, g q) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hs.compl fun _ hq => abs_of_neg (not_le.mp hq)
  rw [← integral_add_compl hs hi.abs,h₁,h₂]
  linarith [(abs_lt.mp (h S hs)).2,(abs_lt.mp (h Sᶜ hs.compl)).1]

theorem select_event {f : ℝ → ℂ} (hm : Measurable f) (hi : Integrable f)
    (hn : (∫ q, ‖f q‖) = 1) :
    ∃ S : Set ℝ, MeasurableSet S ∧ 1/4 ≤ ‖∫ q in S, f q‖ := by
  by_contra! h
  have hr : (∫ q, |RCLike.re (f q)|) < 1/2 := by
    refine sign_bound (Complex.continuous_re.measurable.comp hm) hi.re ?_
    intro S hS
    rw [integral_re hi.integrableOn]
    exact (Complex.abs_re_le_norm _).trans_lt (h S hS)
  have hj : (∫ q, |RCLike.im (f q)|) < 1/2 := by
    refine sign_bound (Complex.continuous_im.measurable.comp hm) hi.im ?_
    intro S hS
    rw [integral_im hi.integrableOn]
    exact (Complex.abs_im_le_norm _).trans_lt (h S hS)
  have he : (∫ q, ‖f q‖) ≤ ∫ q, |RCLike.re (f q)| + |RCLike.im (f q)| :=
    integral_mono hi.norm (hi.re.abs.add hi.im.abs) (fun q =>
      Complex.norm_le_abs_re_add_abs_im (f q))
  rw [integral_add hi.re.abs hi.im.abs,hn] at he
  linarith

variable [CompleteSpace E]

theorem translate_coefficient {x : Kin E} (hx : ‖x‖ = 1) (a : ℝ) :
    ∃ (S : Set ℝ) (hS : MeasurableSet S), 1/4 ≤ ‖⟪shift a x,read hS x⟫_ℂ‖ := by
  let u := fourier.symm (shift a x)
  let v := fourier.symm x
  let f := fun q : ℝ => ⟪u q,v q⟫_ℂ
  have hm : Measurable f :=
    (continuous_inner.comp_stronglyMeasurable
      ((Lp.stronglyMeasurable u).prodMk (Lp.stronglyMeasurable v))).measurable
  have hn : (∫ q, ‖f q‖) = 1 := by
    calc
      _ = ∫ q : ℝ, ‖v q‖^2 := by
        apply integral_congr_ae
        filter_upwards [inverse_shift_ae a x] with q hq
        change ‖⟪fourier.symm (shift a x) q,fourier.symm x q⟫_ℂ‖ = _
        rw [hq,inner_smul_left,norm_mul,RCLike.norm_conj,Weyl.phase_norm,one_mul,
          inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _)]
      _ = 1 := by rw [integral_norm_sq,show ‖v‖ = 1 from (fourier.symm.norm_map x).trans hx,one_pow]
  obtain ⟨S,hS,h⟩ := select_event hm (L2.integrable_inner u v) hn
  refine ⟨S,hS,?_⟩
  rw [read_coefficient]
  exact h

#print axioms select_event
#print axioms translate_coefficient

end ADM.Gowdy.ArealHardy
