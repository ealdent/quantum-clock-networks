import TorusAntiWickLattice

/-! # Isolating one imaginary quadrature of the full torus Gaussian law -/

noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Quadrature

open MeasureTheory ProbabilityTheory Set
open scoped Real ENNReal NNReal

abbrev Labels := AllMode → ℂ

def Y (i : AllMode) (z : Labels) := (z i).im

def setY (i : AllMode) (z : Labels) (y : ℝ) := Function.update z i ⟨(z i).re, y⟩

def mirror (i : AllMode) (z : Labels) := setY i z (-Y i z)

theorem measurable_Y (i : AllMode) : Measurable (Y i) :=
  Complex.measurable_im.comp (measurable_pi_apply i)

private theorem measurable_setY_of (i : AllMode) {u : Labels → ℝ} (hu : Measurable u) :
    Measurable (fun z => setY i z (u z)) :=
  (measurable_update' (a := i) (X := fun _ => ℂ)).comp
    (measurable_id.prodMk (Complex.measurableEquivRealProd.symm.measurable.comp
      ((Complex.measurable_re.comp (measurable_pi_apply i)).prodMk hu)))

theorem measurable_setY (i : AllMode) (y : ℝ) : Measurable (fun z => setY i z y) :=
  measurable_setY_of i measurable_const

private abbrev v : ℝ≥0 := ⟨1 / 2, by norm_num⟩
private abbrev axis := gaussianReal 0 v

private theorem v_ne_zero : v ≠ 0 := by
  change (⟨1 / 2, _⟩ : ℝ≥0) ≠ 0
  norm_num

private theorem split_density (z : ℂ) :
    ENNReal.ofReal (density z) = gaussianPDF 0 v z.re * gaussianPDF 0 v z.im := by
  rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [density, Complex.sq_norm, Complex.normSq_apply, gaussianPDFReal_def, v,
    NNReal.coe_mk, sub_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one,
    show 2 * π * (1 / 2) = π by ring]
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv, Real.mul_self_sqrt Real.pi_pos.le,
    show -(z.re * z.re + z.im * z.im) = -z.re ^ 2 + -z.im ^ 2 by ring,
    div_eq_inv_mul]

/-- The real and imaginary coordinates are independent Gaussians of variance 1/2. -/
private theorem split_plane :
    MeasurePreserving Complex.measurableEquivRealProd plane (axis.prod axis) := by
  refine ⟨Complex.measurableEquivRealProd.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply Complex.measurableEquivRealProd.measurable hs, plane, axis,
    gaussianReal_of_var_ne_zero _ v_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod, withDensity_apply', withDensity_apply']
  simp_rw [split_density]
  exact (Complex.volume_preserving_equiv_real_prod.restrict_preimage hs).lintegral_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p => gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2)

private theorem Y_law (i : AllMode) : MeasurePreserving (Y i) (law AllMode) axis :=
  (measurePreserving_snd.comp split_plane).comp
    (measurePreserving_eval_infinitePi (fun _ : AllMode => plane) i)

theorem interval (i : AllMode) {l r : ℝ} (h : l < r) :
    0 < law AllMode {z | Y i z ∈ Set.Ioo l r} := by
  change 0 < law AllMode (Y i ⁻¹' Ioo l r)
  rw [(Y_law i).measure_preimage measurableSet_Ioo.nullMeasurableSet]
  apply (gaussianReal_absolutelyContinuous' 0 v_ne_zero).pos_mono
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)

/-- Replacing one mode by a fresh sample preserves every finite cylinder probability. -/
private theorem replace_law (i : AllMode) :
    MeasurePreserving (fun p : Labels × ℂ => Function.update p.1 i p.2)
      ((law AllMode).prod plane) (law AllMode) := by
  have hm := measurable_update' (a := i) (X := fun _ => ℂ)
  refine ⟨hm, Measure.eq_infinitePi (fun _ : AllMode => plane) ?_⟩
  intro s t ht
  have pre : (fun p : Labels × ℂ => Function.update p.1 i p.2) ⁻¹' (s : Set AllMode).pi t =
      (s.erase i : Set AllMode).pi t ×ˢ (if i ∈ s then t i else univ) := by
    ext p
    simp only [mem_preimage, Set.update_mem_pi_iff, mem_prod, Finset.coe_erase, Finset.mem_coe]
    apply and_congr_right'
    by_cases hi : i ∈ s <;> simp [hi]
  rw [Measure.map_apply hm (.pi s.countable_toSet ht), pre, Measure.prod_prod, law,
    Measure.infinitePi_pi _ (fun j hj => ht j (Finset.mem_of_mem_erase hj))]
  by_cases hi : i ∈ s
  · rw [if_pos hi]
    exact Finset.prod_erase_mul s (fun j => plane (t j)) hi
  · rw [if_neg hi, measure_univ, mul_one, Finset.erase_eq_of_notMem hi]

/-- Keep the new position with the background and draw the new momentum separately. -/
private def sample (i : AllMode) (p : (Labels × ℝ) × ℝ) : Labels :=
  Function.update p.1.1 i ⟨p.1.2, p.2⟩

private theorem sample_law (i : AllMode) :
    MeasurePreserving (sample i) (((law AllMode).prod axis).prod axis) (law AllMode) :=
  (replace_law i).comp (((MeasurePreserving.id (law AllMode)).prod
    (split_plane.symm Complex.measurableEquivRealProd)).comp
      (measurePreserving_prodAssoc (law AllMode) axis axis))

theorem mirror_law (i : AllMode) :
    MeasurePreserving (mirror i) (law AllMode) (law AllMode) := by
  have hm : Measurable (mirror i) := measurable_setY_of i (measurable_Y i).neg
  have hn : MeasurePreserving (fun y => -y) axis axis :=
    ⟨measurable_id.neg, by rw [axis, gaussianReal_map_neg, neg_zero]⟩
  have he : mirror i ∘ sample i = sample i ∘ Prod.map id (fun y => -y) := by
    funext p
    simp only [Function.comp_apply, mirror, Y, setY, sample, Function.update_self,
      Function.update_idem]
    rfl
  refine ⟨hm, ?_⟩
  conv_lhs => rw [← (sample_law i).map_eq, Measure.map_map hm (sample_law i).measurable, he]
  exact ((sample_law i).comp ((MeasurePreserving.id _).prod hn)).map_eq

/-- Fixing the momentum in the second factor leaves the first factor's zero integral
unchanged, even if the second factor uses the position of the same mode. -/
theorem centered (i : AllMode) {g : ℝ → ℝ} {f : Labels → ℝ}
    (hg : Measurable g) (hf : Measurable f) (hz : (∫ z, g (Y i z) ∂law AllMode) = 0)
    (y : ℝ) : (∫ z, g (Y i z) * f (setY i z y) ∂law AllMode) = 0 := by
  have hzero : (∫ x, g x ∂axis) = 0 := by
    rw [← (Y_law i).map_eq, integral_map (measurable_Y i).aemeasurable hg.aestronglyMeasurable]
    exact hz
  have hm : Measurable (fun z => g (Y i z) * f (setY i z y)) :=
    (hg.comp (measurable_Y i)).mul (hf.comp (measurable_setY i y))
  rw [← (sample_law i).map_eq, integral_map (sample_law i).measurable.aemeasurable
    hm.aestronglyMeasurable]
  simp only [sample, Y, setY, Function.update_self, Function.update_idem]
  simp_rw [mul_comm (g _)]
  rw [integral_prod_mul (fun p : Labels × ℝ => f (Function.update p.1 i ⟨p.2, y⟩)) g,
    hzero, mul_zero]

#print axioms mirror_law
#print axioms centered
#print axioms interval

end ADM.Quantum.AntiWick.Infinite.Quadrature
