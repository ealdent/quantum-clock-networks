import ChernHilbertMultiplier
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Measure.Support

/-! # Exact support spectrum of the integrated Chern–Simons coordinate -/
noncomputable section
namespace ADM.Quantum.Chern.Hilbert
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

variable {K : Set ℝ} [CompactSpace K] (μ : Measure K)
abbrev gap (z : ℂ) := algebraMap ℂ (Space μ →L[ℂ] Space μ) z - cs μ

theorem gap_ae (z : ℂ) (v : Space μ) :
    ⇑(gap μ z v) =ᵐ[μ] fun x => (z - coordinate K x) * v x := by
  rw [gap,ContinuousLinearMap.sub_apply,ContinuousLinearMap.algebraMap_apply]
  filter_upwards [Lp.coeFn_sub (z • v) (cs μ v),Lp.coeFn_smul z v,cs_ae μ v] with x h i j
  rw [h,Pi.sub_apply,i,j,Pi.smul_apply,smul_eq_mul,sub_mul]

private theorem inverse_off_support {z : ℂ} (hz : z ∉ coordinate K '' μ.support) :
    IsUnit (gap μ z) := by
  have hc : IsClosed (coordinate K '' μ.support) :=
    (Measure.isClosed_support.isCompact.image (coordinate K).continuous).isClosed
  obtain ⟨r,hr,ha⟩ := Metric.isOpen_iff.mp hc.isOpen_compl z hz
  have sep : ∀ᵐ x ∂μ, r ≤ ‖z-coordinate K x‖ := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    refine le_of_not_gt fun h => ha ?_ ⟨x,hx,rfl⟩
    rwa [Metric.mem_ball,dist_comm,dist_eq_norm]
  let f := fun x => (z-coordinate K x)⁻¹
  have hm : Measurable f := (measurable_const.sub (coordinate K).continuous.measurable).inv
  have hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ r⁻¹ := by
    filter_upwards [sep] with x hx
    change ‖(z - coordinate K x)⁻¹‖ ≤ r⁻¹
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hr hx
  let B := multiply μ f hm hb
  rw [isUnit_iff_exists]
  refine ⟨B, ContinuousLinearMap.ext fun v => Lp.ext ?_,
    ContinuousLinearMap.ext fun v => Lp.ext ?_⟩
  · filter_upwards [gap_ae μ z (B v),multiply_ae μ f hm hb v,sep] with x e a h
    change gap μ z (B v) x = v x
    rw [e,a,show f x = (z-coordinate K x)⁻¹ from rfl,← mul_assoc,mul_inv_cancel₀ (norm_pos_iff.mp (hr.trans_le h)),one_mul]
  · filter_upwards [multiply_ae μ f hm hb (gap μ z v),gap_ae μ z v,sep] with x e a h
    change B (gap μ z v) x = v x
    rw [e,a,show f x = (z-coordinate K x)⁻¹ from rfl,← mul_assoc,inv_mul_cancel₀ (norm_pos_iff.mp (hr.trans_le h)),one_mul]

variable [IsFiniteMeasure μ]

theorem approximate_eigen {x : K} (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r) :
    ∃ v : Space μ, 0 < ‖v‖ ∧ ‖gap μ (coordinate K x) v‖ ≤ r * ‖v‖ := by
  let s := {y : K | ‖coordinate K x - coordinate K y‖ < r}
  have hs : IsOpen s := isOpen_lt (continuous_const.sub (coordinate K).continuous).norm continuous_const
  have hm : 0 < μ s := (Measure.mem_support_iff_forall x).mp hx s
    (hs.mem_nhds (by change ‖_ - _‖ < r; rw [sub_self,norm_zero]; exact hr))
  let v := indicatorConstLp 2 hs.measurableSet (measure_ne_top μ s) (1:ℂ)
  refine ⟨v,?_,?_⟩
  · unfold v
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hm.ne' (measure_ne_top μ s)) _
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hv : ⇑v =ᵐ[μ] s.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
    filter_upwards [gap_ae μ (coordinate K x) v,hv] with y hy e
    rw [hy,norm_mul]
    by_cases h : y ∈ s
    · exact mul_le_mul_of_nonneg_right (le_of_lt h) (norm_nonneg _)
    · rw [e,Set.indicator_of_notMem h,norm_zero,mul_zero,mul_zero]

theorem spectrum_eq : spectrum ℂ (cs μ) = coordinate K '' μ.support := by
  ext z
  rw [spectrum.mem_iff]
  refine ⟨fun h => Classical.byContradiction fun e => h (inverse_off_support μ e),?_⟩
  rintro ⟨x,hx,rfl⟩ h
  obtain ⟨B,hB⟩ := h.exists_left_inv
  have hpos : 0 < ‖B‖ + 1 := by positivity
  obtain ⟨v,hv,he⟩ := approximate_eigen μ hx (inv_pos.mpr hpos)
  have hlt : ‖B‖ * (‖B‖+1)⁻¹ < 1 := by rw [← div_eq_mul_inv,div_lt_one hpos]; linarith
  apply lt_irrefl ‖v‖
  calc
    ‖v‖ = ‖B (gap μ (coordinate K x) v)‖ := by
      rw [← ContinuousLinearMap.mul_apply,hB,ContinuousLinearMap.one_apply]
    _ ≤ ‖B‖ * ‖gap μ (coordinate K x) v‖ := B.le_opNorm _
    _ ≤ ‖B‖ * ((‖B‖+1)⁻¹ * ‖v‖) := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ < ‖v‖ := by rw [← mul_assoc]; exact mul_lt_of_lt_one_left hv hlt

theorem norm_le_iff [NoAtoms μ] [NeZero μ] {r : ℝ} (hr : 0 ≤ r) :
    ‖cs μ‖ ≤ r ↔ ∀ x ∈ μ.support, |(x : ℝ)| ≤ r := by
  haveI := nontrivial μ
  constructor
  · intro h x hx
    have e : coordinate K x ∈ spectrum ℂ (cs μ) := by rw [spectrum_eq]; exact ⟨x,hx,rfl⟩
    simpa only [coordinate_apply,Complex.norm_real,Real.norm_eq_abs] using
      (spectrum.norm_le_norm_of_mem e).trans h
  · intro h
    apply (cs μ).opNorm_le_bound hr
    intro v
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [cs_ae μ v, Measure.support_mem_ae (μ := μ)] with x e hx
    rw [e,norm_mul,coordinate_apply,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)

theorem interval_support {a b : ℝ} (hab : a < b) :
    (interval a b).support = univ := by
  apply eq_univ_of_forall
  intro x
  apply Metric.nhds_basis_ball.mem_measureSupport.mpr
  intro r hr
  rw [interval,(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  let c := max a ((x : ℝ)-r/2)
  let d := min b ((x : ℝ)+r/2)
  have e : c < d := by
    unfold c d
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    exact ⟨⟨hab,by linarith [x.property.1]⟩,⟨by linarith [x.property.2],by linarith⟩⟩
  have pos : 0 < volume (Icc c d) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr e)
  refine pos.trans_le (measure_mono ?_)
  intro y hy
  obtain ⟨⟨ha,hc⟩,hb,hd⟩ := (show (a ≤ y ∧ (x : ℝ) - r/2 ≤ y) ∧
      y ≤ b ∧ y ≤ (x : ℝ) + r/2 from ⟨max_le_iff.mp hy.1,le_min_iff.mp hy.2⟩)
  refine ⟨⟨y,ha,hb⟩,?_,rfl⟩
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
  change -r < y - (x : ℝ) ∧ y - (x : ℝ) < r
  constructor <;> linarith

theorem interval_spectrum {a b : ℝ} (hab : a < b) :
    spectrum ℂ (cs (interval a b)) = Complex.ofReal '' Icc a b := by
  rw [spectrum_eq,interval_support hab,image_univ]
  exact Set.ext fun _ => ⟨by rintro ⟨x,rfl⟩; exact ⟨x,x.property,rfl⟩,
    by rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩⟩

theorem interval_norm {a b : ℝ} (hab : a < b) :
    ‖cs (interval a b)‖ = max |a| |b| := by
  haveI := interval_nonzero hab
  have h := norm_le_iff (interval a b) (norm_nonneg (cs (interval a b)))
  rw [interval_support hab] at h
  apply le_antisymm
  · apply (norm_le_iff _ (le_max_of_le_left (abs_nonneg _))).mpr
    intro x _
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans x.property.1),
      x.property.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  · exact max_le (h.mp le_rfl ⟨a,le_rfl,hab.le⟩ trivial) (h.mp le_rfl ⟨b,hab.le,le_rfl⟩ trivial)

#print axioms interval_support
#print axioms interval_spectrum
#print axioms interval_norm
#print axioms approximate_eigen
#print axioms spectrum_eq
#print axioms norm_le_iff
end ADM.Quantum.Chern.Hilbert
