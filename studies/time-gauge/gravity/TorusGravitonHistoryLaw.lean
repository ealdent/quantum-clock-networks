import TorusGravitonHistoryWindow

/-! # The joint probability law of the sampled scale and detector output -/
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

/-- A finite readout with a measurable probability kernel, before imposing
normalization. The number of outcomes can vary with the quantum parameter. -/
structure Experiment where
  n : ℕ
  out : Fin n → ℝ
  p : ℝ → Fin n → ℝ

namespace Experiment
variable {q : Experiment} {μ : Measure ℝ} {B : Set (ℝ × ℝ)}

structure Valid (q : Experiment) : Prop where
  meas : ∀ i, Measurable (fun t => q.p t i)
  nonneg : ∀ t i, 0 ≤ q.p t i
  total : ∀ t, ∑ i, q.p t i = 1

def sectionAt (q : Experiment) (B : Set (ℝ × ℝ)) (i : Fin q.n) :=
  (fun t => (t,q.out i)) ⁻¹' B

def likelihood (q : Experiment) (B : Set (ℝ × ℝ)) (t : ℝ) :=
  ∑ i, (q.sectionAt B i).indicator (fun v => q.p v i) t

def joint (q : Experiment) (μ : Measure ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum fun i : Fin q.n =>
    Measure.map (fun t : ℝ => (t,q.out i))
      (μ.withDensity (fun t => ENNReal.ofReal (q.p t i)))

theorem section_meas (q : Experiment) (hb : MeasurableSet B) (i : Fin q.n) :
    MeasurableSet (q.sectionAt B i) :=
  (measurable_id.prodMk measurable_const) hb

theorem Valid.bound (v : Valid q) (t : ℝ) (i : Fin q.n) : q.p t i ≤ 1 :=
  (Finset.single_le_sum (f:=q.p t) (fun j _ => v.nonneg t j) (Finset.mem_univ i)).trans_eq
    (v.total t)

theorem Valid.integrable [IsFiniteMeasure μ] (v : Valid q) (i : Fin q.n) :
    Integrable (fun t => q.p t i) μ := by
  refine (integrable_const (1:ℝ)).mono' (v.meas i).aestronglyMeasurable ?_
  exact ae_of_all _ fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (v.nonneg t i)]; exact v.bound t i

theorem Valid.likelihood_range (v : Valid q) (B : Set (ℝ × ℝ)) (t : ℝ) :
    q.likelihood B t ∈ Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun u _ => v.nonneg u i) _,
    le_trans ?_ (v.total t).le⟩
  exact Finset.sum_le_sum fun i _ => Set.indicator_le_self' (fun u _ => v.nonneg u i) t

theorem Valid.measurable (v : Valid q) (hb : MeasurableSet B) :
    Measurable (q.likelihood B) :=
  Finset.measurable_sum _ fun i _ => (v.meas i).indicator (q.section_meas hb i)

theorem Valid.joint_apply [IsFiniteMeasure μ] (v : Valid q) (hb : MeasurableSet B) :
    q.joint μ B = ENNReal.ofReal (∫ t, q.likelihood B t ∂μ) := by
  have hi (i : Fin q.n) (_ : i ∈ Finset.univ) :
      Integrable ((q.sectionAt B i).indicator (fun t => q.p t i)) μ :=
    (v.integrable i).indicator (q.section_meas hb i)
  have hp (i : Fin q.n) (_ : i ∈ Finset.univ) :
      0 ≤ ∫ t, (q.sectionAt B i).indicator (fun v => q.p v i) t ∂μ :=
    integral_nonneg (Set.indicator_nonneg fun t _ => v.nonneg t i)
  rw [joint,Measure.sum_apply _ hb,tsum_fintype,show q.likelihood B =
    fun t => ∑ i, (q.sectionAt B i).indicator (fun v => q.p v i) t from rfl,
    integral_finset_sum _ hi,ENNReal.ofReal_sum_of_nonneg hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have H : Measurable (fun t : ℝ => (t,q.out i)) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply H hb]
  change (μ.withDensity (fun t => ENNReal.ofReal (q.p t i))) (q.sectionAt B i) = _
  rw [withDensity_apply _ (q.section_meas hb i),integral_indicator (q.section_meas hb i),
    ofReal_integral_eq_lintegral_ofReal (v.integrable i).integrableOn
      (ae_of_all _ fun t => v.nonneg t i)]

theorem Valid.joint_real [IsFiniteMeasure μ] (v : Valid q) (hb : MeasurableSet B) :
    (q.joint μ).real B = ∫ t, q.likelihood B t ∂μ := by
  rw [Measure.real_def,v.joint_apply hb,ENNReal.toReal_ofReal]
  exact integral_nonneg fun t => (v.likelihood_range B t).1

theorem Valid.joint_probability [IsProbabilityMeasure μ] (v : Valid q) :
    IsProbabilityMeasure (q.joint μ) where
  measure_univ := by
    have h : q.likelihood univ = fun _ => 1 := by
      funext t
      simp [likelihood,sectionAt,v.total]
    rw [v.joint_apply MeasurableSet.univ,h]
    simp

theorem Valid.first [IsProbabilityMeasure μ] (v : Valid q) :
    (q.joint μ).map Prod.fst = μ := by
  apply Measure.ext
  intro V hV
  have h : q.likelihood (Prod.fst ⁻¹' V) = V.indicator (fun _ => 1) := by
    funext t
    by_cases ht : t ∈ V <;> simp [likelihood,sectionAt,ht,v.total]
  rw [Measure.map_apply measurable_fst hV,v.joint_apply (measurable_fst hV),h,
    integral_indicator hV,setIntegral_const,smul_eq_mul,mul_one,Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

#print axioms Valid.joint_real
#print axioms Valid.joint_probability
#print axioms Valid.first
end Experiment

end ADM.Quantum.Osgood.Pair.History
