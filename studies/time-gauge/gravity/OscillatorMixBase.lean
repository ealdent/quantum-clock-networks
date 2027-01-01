import OscillatorStates

/-! # Positive bounded response kernels mixed over the old variance space -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Mix
open TorusSpace Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology NNReal
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2200


def weight (t : ℝ) (s : ℝ≥0) := Real.exp (-t * (s:ℝ))

def kernel (κ : ℝ) (μ : Measure ℝ≥0) (f g u v : R) :=
  ∫ s : ℝ≥0, twisted κ s f g u v ∂μ

def Valid (κ : ℝ) (μ : Measure ℝ≥0) : Prop :=
  ∀ {ι : Type} (f g : ι → R), ADM.Gowdy.Product.Gram.Positive
    (fun i j => kernel κ μ (f i) (g i) (f j) (g j))

def char (κ : ℝ) (μ : Measure ℝ≥0) (f g : R) :=
  ∫ s : ℝ≥0, chi κ s f g ∂μ

variable {κ t : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]

theorem kernel_char (κ : ℝ) (μ : Measure ℝ≥0) (f g u v : R) :
    kernel κ μ f g u v = Complex.exp (Complex.I*symp f g u v/2) * char κ μ (u-f) (v-g) :=
  integral_const_mul _ _

theorem normalized (κ : ℝ) : char κ μ 0 0 = 1 := by
  simp [char,chi_origin]

omit [IsProbabilityMeasure μ] in
theorem rotated {m : ℝ} (hm : 0 < m) (L : R) (X Y : R × R) :
    kernel (m^2) μ (rotate m L X).1 (rotate m L X).2 (rotate m L Y).1 (rotate m L Y).2 =
      kernel (m^2) μ X.1 X.2 Y.1 Y.2 := by
  exact integral_congr_ae (Eventually.of_forall fun _ => rotate_twisted hm L _ X Y)

theorem coordinates (κ : ℝ) (μ : Measure ℝ≥0) (f : R) :
    char κ μ f 0 = ∫ s : ℝ≥0, Variance.phase (Real.sqrt s) f 1 ∂μ :=
  integral_congr_ae (Eventually.of_forall fun s => chi_coordinate _ s.property _)

theorem weight_pos (t : ℝ) (s : ℝ≥0) : 0 < weight t s := Real.exp_pos _

theorem weight_le (ht : 0 ≤ t) (s : ℝ≥0) : weight t s ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) s.property)

theorem decay {x : ℝ} (ht : 0 < t) : x * Real.exp (-t*x) ≤ 1/t := by
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) ht]
  linarith [Real.add_one_le_exp (t*x)]

theorem exp_tilt (κ s : ℝ) (f g u v : R) :
    twisted κ s f g u v = Complex.exp (tilt κ s f g u v) := by
  rw [twisted,chi,←Complex.exp_add,tilt]
  congr 1
  ring

theorem tilt_nonpos (hk : 0 ≤ κ) (s : ℝ≥0) (f g u v : R) :
    (tilt κ s f g u v).re ≤ 0 := by
  have h : 0 ≤ variance (u-f) + κ * variance (v-g) :=
    add_nonneg (variance_nonneg _) (mul_nonneg hk (variance_nonneg _))
  rw [tilt,B_self,B_self,symp,B,B]
  simp
  exact div_nonneg (mul_nonneg s.property h) (by norm_num)

theorem integrable_kernel (hk : 0 ≤ κ) (f g u v : R) :
    Integrable (fun s : ℝ≥0 => twisted κ s f g u v) μ := by
  refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun s => ?_)
  · exact (show Continuous (fun s : ℝ≥0 => twisted κ s f g u v) by
      simp only [twisted,chi]; fun_prop).aestronglyMeasurable
  · rw [exp_tilt,Complex.norm_exp,Real.exp_le_one_iff]
    exact tilt_nonpos hk s _ _ _ _

theorem sufficient (hk : 0 < κ) (hs : ∀ᵐ s : ℝ≥0 ∂μ, floorVariance (Real.sqrt κ) ≤ s) :
    Valid κ μ := by
  intro ι f g S c
  let F (i j : ι) (s : ℝ≥0) :=
    conj (c i)*c j*twisted κ s (f i) (g i) (f j) (g j)
  have hi (i j : ι) : Integrable (F i j) μ :=
    (integrable_kernel hk.le _ _ _ _).const_mul _
  have hr (i : ι) : Integrable (fun s => ∑ j ∈ S, F i j s) μ :=
    integrable_finset_sum _ (fun j _ => hi i j)
  have he : (∫ s, ∑ i ∈ S, ∑ j ∈ S, F i j s ∂μ) =
      ∑ i ∈ S, ∑ j ∈ S, conj (c i)*c j*kernel κ μ (f i) (g i) (f j) (g j) := by
    rw [integral_finset_sum _ (fun i _ => hr i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  rw [←he]
  change 0 ≤ RCLike.re (∫ s, ∑ i ∈ S, ∑ j ∈ S, F i j s ∂μ)
  rw [←integral_re (integrable_finset_sum S (fun i _ => hr i))]
  apply integral_nonneg_of_ae
  filter_upwards [hs] with s h
  exact (positive_iff κ s).mpr ⟨hk,h⟩ f g S c

#print axioms coordinates
#print axioms sufficient
end ADM.Quantum.HalfFock.Oscillator.Mix
