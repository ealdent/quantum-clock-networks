import MovingGaugeJac

/-! # A finite Gaussian comparison via opposite perturbations -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MeasurableSpace V] [BorelSpace V] {γ : Measure V}

/-- Standard centred Gaussian, with its normalising constant absorbed
into a positive density against a Haar measure. -/
def Standard (γ : Measure V) : Prop :=
  ∃ (ν : Measure V) (_ : ν.IsAddHaarMeasure) (c : ℝ), 0 ≤ c ∧
    Integrable (density c) ν ∧ γ = ν.withDensity (fun x => ENNReal.ofReal (density c x))

variable [FiniteDimensional ℝ V]

private theorem plus_change {ν : Measure V} [ν.IsAddHaarMeasure]
    {s : Set V} (hs : MeasurableSet s) {f : V → V} {f' : V → V →L[ℝ] V}
    (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) (hi : Set.InjOn f s)
    {g : V → ℝ} (hg : Integrable g ν) (hp : ∀ x, 0 ≤ g x) :
    Integrable (fun x => |(f' x).det| * g (f x)) (ν.restrict s) ∧
    (∫ x in s, |(f' x).det| * g (f x) ∂ν) ≤ ∫ x, g x ∂ν := by
  have hd (x : V) (hx : x ∈ s) := (hf x hx).hasFDerivWithinAt (s:=s)
  refine ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul ν hs hd hi g).mp hg.integrableOn,?_⟩
  exact (integral_image_eq_integral_abs_det_fderiv_smul ν hs hd hi g).symm.trans_le
    (setIntegral_le_integral hg (Eventually.of_forall hp))

theorem finite_of_det [IsProbabilityMeasure γ] (hg : Standard γ)
    {s : Set V} (hs : MeasurableSet s)
    {K : V → V} {D : V → V →L[ℝ] V} (hK : Measurable K)
    (hD : ∀ x ∈ s, HasFDerivAt K (D x) x)
    (hp : Set.InjOn (fun x => x + K x) s) (hm : Set.InjOn (fun x => x - K x) s)
    {B d : ℝ} (hd : d < 1)
    (hb : ∀ x ∈ s, ‖K x‖ ≤ B) (ha : ∀ x ∈ s, 1-d ≤
      |(ContinuousLinearMap.id ℝ V + D x).det| * |(ContinuousLinearMap.id ℝ V - D x).det|)
    {f : V → ℝ} (hf : Measurable f) {C : ℝ} (hc : ∀ x, ‖f x‖ ≤ C) (t : ℝ) :
    2*t * (∫ x in s, f (x + K x) ∂γ) ≤ price B d * (∫ x, (f x)^2 ∂γ) + t^2 := by
  obtain ⟨ν,hν,c,hc',hcI,hγ⟩ := hg
  have hmc : Measurable (fun x : V => ENNReal.ofReal (density c x)) :=
    (show Continuous (density (V:=V) c) by unfold density; fun_prop).measurable.ennreal_ofReal
  have hnorm : ∫ x, density c x ∂ν = 1 := by
    have hn : ∫ _ : V, (1:ℝ) ∂γ = 1 := by simp
    rw [hγ,integral_withDensity_eq_integral_toReal_smul hmc
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hn
    simpa only [smul_eq_mul,mul_one,ENNReal.toReal_ofReal (density_nn hc' _)] using hn
  have hi : Integrable (fun x => density c x * (f x)^2) ν := by
    simpa only [mul_comm] using hcI.bdd_mul (hf.pow_const 2).aestronglyMeasurable
      ⟨C^2,fun x => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hc x) _⟩
  have hl : Integrable (fun x => density c x * f (x + K x)) (ν.restrict s) :=
    by simpa only [Function.comp_apply, id_eq, mul_comm] using (hcI.restrict (s:=s)).bdd_mul (hf.comp (measurable_id.add hK)).aestronglyMeasurable ⟨C,fun x => hc _⟩
  let I := ContinuousLinearMap.id ℝ V
  have hp' : ∀ x ∈ s, HasFDerivAt (fun y => y + K y) (I + D x) x :=
    fun x hx => (hasFDerivAt_id x).add (hD x hx)
  have hm' : ∀ x ∈ s, HasFDerivAt (fun y => y - K y) (I - D x) x :=
    fun x hx => (hasFDerivAt_id x).sub (hD x hx)
  obtain ⟨ip,lp⟩ := plus_change hs hp' hp hi (fun x => mul_nonneg (density_nn hc' _) (sq_nonneg _))
  obtain ⟨im,lm⟩ := plus_change hs hm' hm hcI (density_nn hc')
  rw [hnorm] at lm
  rw [hγ,setIntegral_withDensity_eq_setIntegral_toReal_smul hmc
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs,
    integral_withDensity_eq_integral_toReal_smul hmc (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nn hc' _),smul_eq_mul]
  have H := add_le_add (mul_le_mul_of_nonneg_left lp (price_pos B hd).le)
    (mul_le_mul_of_nonneg_left lm (sq_nonneg t))
  rw [mul_one] at H
  refine le_trans ?_ H
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (ip.const_mul _) (im.const_mul _)]
  refine setIntegral_mono_on (hl.const_mul _) ((ip.const_mul _).add (im.const_mul _)) hs fun x hx => ?_
  have h := paired_young
    (mul_nonneg (price_pos B hd).le (mul_nonneg (abs_nonneg _) (density_nn hc' _)))
    (mul_nonneg (abs_nonneg _) (density_nn hc' _))
    (paired_kernel hd hc' x (K x) (D x) (hb x hx) (ha x hx)) (f (x+K x)) t
  exact h.trans_eq (by dsimp only [I]; ring)

theorem finite_comparison [IsProbabilityMeasure γ] (hg : Standard γ)
    (b : OrthonormalBasis ι ℝ V) {s : Set V} (hs : MeasurableSet s)
    {K : V → V} {D : V → V →L[ℝ] V} (hK : Measurable K)
    (hD : ∀ x ∈ s, HasFDerivAt K (D x) x)
    (hp : Set.InjOn (fun x => x + K x) s) (hm : Set.InjOn (fun x => x - K x) s)
    {B d : ℝ} (hd : d < 1)
    (hb : ∀ x ∈ s, ‖K x‖ ≤ B) (ha : ∀ x ∈ s, ∑ i, ‖D x (b i)‖^2 ≤ d)
    {f : V → ℝ} (hf : Measurable f) {C : ℝ} (hc : ∀ x, ‖f x‖ ≤ C) (t : ℝ) :
    2*t * (∫ x in s, f (x + K x) ∂γ) ≤ price B d * (∫ x, (f x)^2 ∂γ) + t^2 := by
  exact finite_of_det hg hs hK hD hp hm hd hb
    (fun x hx => (sub_le_sub_left (ha x hx) 1).trans (paired_clm b (D x))) hf hc t

#print axioms finite_of_det
#print axioms finite_comparison
end ADM.MovingGauge
