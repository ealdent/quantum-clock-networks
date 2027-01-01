import TorusGravitonHistoryAverage
import TorusGravitonHistoryLaw

/-! # The joint Borel law as a physical measurement on a single history -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.History
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End vacuum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum rate)
open Sample (Hilbert)
variable {s c a r t h ε δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

variable {n : ℕ} {E : Fin n → End} {K : End} {A : ℝ → End}
  {μ : Measure ℝ} {V : Set ℝ}
variable (D : Dynamics Hilbert)

variable {out : Fin n → ℝ} {B : Set (ℝ × ℝ)}

def result (out : Fin n → ℝ) (E : Fin n → End) (z : D.Reduced) : Experiment :=
  ⟨n,out,fun t i => Sample.ev (D.read t z) (E i)⟩

theorem valid_result (out : Fin n → ℝ) (he : Sample.IsPOVM E) {z : D.Reduced}
    (hz : ‖z‖ = 1) : (result D out E z).Valid where
  meas i := by
    have hr : Continuous (fun t => D.read t z) :=
      D.read_joint.comp (continuous_id.prodMk continuous_const)
    exact (Complex.continuous_re.comp (hr.inner ((E i).continuous.comp hr))).measurable
  nonneg t i := he.positive i (D.read t z)
  total t := by
    change ∑ i, Sample.ev (D.read t z) (E i) = 1
    rw [← map_sum,he.total,Sample.ev_one,LinearIsometryEquiv.norm_map,hz,one_pow]

/-- Integrate each outcome over the scale section of the requested Borel set.
The bounded operator lives at the launch reference. -/
def record (μ : Measure ℝ) (out : Fin n → ℝ) (E : Fin n → End) (B : Set (ℝ × ℝ)) : End :=
  ∑ i, averaged D (μ.restrict ((fun t => (t,out i)) ⁻¹' B)) (E i)

theorem record_total [IsProbabilityMeasure μ] (hd : Regular D)
    (out : Fin n → ℝ) (he : Sample.IsPOVM E) :
    record D μ out E univ = 1 := by
  simp only [record,preimage_univ,Measure.restrict_univ]
  exact averaged_total D hd he

theorem record_positive [IsFiniteMeasure μ] (hd : Regular D)
    (out : Fin n → ℝ) (he : Sample.IsPOVM E) (B : Set (ℝ × ℝ)) :
    Sample.Positive (record D μ out E B) := by
  intro x
  rw [record,map_sum]
  exact Finset.sum_nonneg fun i _ => averaged_positive D hd (he.positive i) x

theorem record_sa [IsFiniteMeasure μ] (hd : Regular D) (out : Fin n → ℝ)
    (he : Sample.IsPOVM E) (B : Set (ℝ × ℝ)) : IsSelfAdjoint (record D μ out E B) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪record D μ out E B x,y⟫_ℂ = ⟪x,record D μ out E B y⟫_ℂ
  rw [record,ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (averaged_sa D hd (he.selfadjoint i) (μ:=μ.restrict ((fun t => (t,out i)) ⁻¹' B))).isSymmetric x y

theorem real_averaged [IsFiniteMeasure μ] (hd : Regular D) (K : End) (z : D.Reduced) :
    Sample.ev (D.read 0 z) (averaged D μ K) =
      ∫ t, Sample.ev (D.read t z) K ∂μ := by
  have hi : Integrable (fun t => D.atReference t K) μ :=
    (integrable_const ‖K‖).mono' (hd K).aestronglyMeasurable
      (ae_of_all _ fun t => reference_bound D t K)
  let x := D.read 0 z
  have hm : Integrable (fun t => ⟪x,D.atReference t K x⟫_ℂ) μ :=
    (innerSL ℂ x).integrable_comp ((ContinuousLinearMap.apply ℂ Hilbert x).integrable_comp hi)
  simp_rw [reference_inner D] at hm
  unfold x at hm
  simp only [D.read_transport] at hm
  rw [Sample.ev_eq,averaged_inner D hd]
  simp only [D.read_transport,Sample.ev_eq]
  exact (integral_re hm).symm

/-- Every measurable joint-event probability comes from an effect on the
averaged physical quotient. -/
theorem joint_born [IsFiniteMeasure μ] (hd : Regular D) (out : Fin n → ℝ)
    (he : Sample.IsPOVM E) {z : D.Reduced} (hz : ‖z‖ = 1) (hb : MeasurableSet B) :
    ((result D out E z).joint μ).real B =
      (⟪z,D.observable 0 (record D μ out E B) z⟫_ℂ).re := by
  let q := result D out E z
  have v : q.Valid := valid_result D out he hz
  have hi (i : Fin q.n) (_ : i ∈ Finset.univ) :
      Integrable ((q.sectionAt B i).indicator (fun t => q.p t i)) μ :=
    (v.integrable i).indicator (q.section_meas hb i)
  rw [v.joint_real hb,observable_inner]
  change (∫ t, q.likelihood B t ∂μ) = Sample.ev (D.read 0 z) (record D μ out E B)
  unfold Experiment.likelihood
  rw [integral_finset_sum _ hi,record,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (q.section_meas hb i),real_averaged D hd]
  rfl

theorem joint_commutes (μ : Measure ℝ) (out : Fin n → ℝ) (E : Fin n → End)
    (B : Set (ℝ × ℝ)) (d : ℝ) (x : Kin Hilbert) :
    D.lifted 0 (record D μ out E B) (D.W d x) =
      D.W d (D.lifted 0 (record D μ out E B) x) :=
  D.lifted_commutes _ _ _ _

theorem joint_descends (μ : Measure ℝ) (out : Fin n → ℝ) (E : Fin n → End)
    (B : Set (ℝ × ℝ)) (x : tests Hilbert) :
    D.observable 0 (record D μ out E B) (D.classOf x) =
      D.classOf (D.applyTest 0 (record D μ out E B) x) :=
  D.observable_descends _ _ _

#print axioms valid_result
#print axioms record_total
#print axioms record_positive
#print axioms record_sa
#print axioms joint_born
#print axioms joint_commutes
#print axioms joint_descends

end ADM.Quantum.Osgood.Pair.History
