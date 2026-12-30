import TorusGravitonHistoryEffects

/-! # Measuring with no chosen query slice -/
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

/-- Op-norm continuity of these transports holds for the clipped dynamics.
It is stronger than strong continuity of a generic history. -/
def Regular := ∀ B : End, Continuous (fun t => D.atReference t B)

theorem regular_flow (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h : ℝ) : Regular (flow β ρ w h) := reference_cont β ρ w h

theorem reference_inner (t : ℝ) (B : End) (x y : Hilbert) :
    ⟪x,D.atReference t B y⟫_ℂ = ⟪D.U 0 t x,B (D.U 0 t y)⟫_ℂ := by
  rw [← (D.U 0 t).inner_map_map,D.atReference_apply,D.comp,D.self]

theorem reference_bound (t : ℝ) (B : End) : ‖D.atReference t B‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v => ?_
  rw [D.atReference_apply,LinearIsometryEquiv.norm_map]
  exact (B.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

def averaged (μ : Measure ℝ) (B : End) : End := ∫ t, D.atReference t B ∂μ

theorem averaged_inner [IsFiniteMeasure μ] (hd : Regular D) (B : End) (x y : Hilbert) :
    ⟪x,averaged D μ B y⟫_ℂ = ∫ t, ⟪D.U 0 t x,B (D.U 0 t y)⟫_ℂ ∂μ := by
  have hi : Integrable (fun t => D.atReference t B) μ :=
    (integrable_const ‖B‖).mono' (hd B).aestronglyMeasurable
      (ae_of_all _ fun t => reference_bound D t B)
  have hy : Integrable (fun t => D.atReference t B y) μ :=
    (ContinuousLinearMap.apply ℂ Hilbert y).integrable_comp hi
  rw [averaged,ContinuousLinearMap.integral_apply hi,← integral_inner hy]
  exact integral_congr_ae (ae_of_all _ fun t => reference_inner D t B x y)

theorem averaged_positive [IsFiniteMeasure μ] (hd : Regular D)
    (hp : Sample.Positive K) : Sample.Positive (averaged D μ K) := by
  intro x
  have hi : Integrable (fun t => D.atReference t K) μ :=
    (integrable_const ‖K‖).mono' (hd K).aestronglyMeasurable
      (ae_of_all _ fun t => reference_bound D t K)
  have hm : Integrable (fun t => ⟪x,D.atReference t K x⟫_ℂ) μ :=
    (innerSL ℂ x).integrable_comp ((ContinuousLinearMap.apply ℂ Hilbert x).integrable_comp hi)
  simp_rw [reference_inner D] at hm
  rw [Sample.ev_eq,averaged_inner D hd]
  change 0 ≤ RCLike.re (∫ t, ⟪D.U 0 t x,K (D.U 0 t x)⟫_ℂ ∂μ)
  rw [← integral_re hm]
  exact integral_nonneg fun t => hp (D.U 0 t x)

theorem averaged_sa [IsFiniteMeasure μ] (hd : Regular D)
    (hk : IsSelfAdjoint K) : IsSelfAdjoint (averaged D μ K) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪averaged D μ K x,y⟫_ℂ = ⟪x,averaged D μ K y⟫_ℂ
  rw [← inner_conj_symm,averaged_inner D hd,averaged_inner D hd,← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun t => by
    dsimp only
    rw [inner_conj_symm]
    exact hk.isSymmetric _ _)

theorem reference_total (t : ℝ) (he : Sample.IsPOVM E) :
    ∑ k, D.atReference t (E k) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.one_apply]
  simp only [D.atReference_apply]
  rw [← map_sum,← ContinuousLinearMap.sum_apply,he.total,ContinuousLinearMap.one_apply,
    D.comp,D.self]

theorem averaged_total [IsProbabilityMeasure μ] (hd : Regular D) (he : Sample.IsPOVM E) :
    ∑ k, averaged D μ (E k) = 1 := by
  have hi (k : Fin n) (_ : k ∈ Finset.univ) : Integrable (fun t => D.atReference t (E k)) μ :=
    (integrable_const ‖E k‖).mono' (hd (E k)).aestronglyMeasurable
      (ae_of_all _ fun t => reference_bound D t (E k))
  unfold averaged
  rw [← integral_finset_sum Finset.univ hi]
  simp only [reference_total D _ he,integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul ℝ]

theorem averaged_povm [IsProbabilityMeasure μ] (hd : Regular D) (he : Sample.IsPOVM E) :
    Sample.IsPOVM (fun k => averaged D μ (E k)) :=
  ⟨fun k => averaged_sa D hd (he.selfadjoint k),fun k => averaged_positive D hd (he.positive k),
    averaged_total D hd he⟩

theorem averaged_physical [IsProbabilityMeasure μ] (hd : Regular D) (he : Sample.IsPOVM E) :
    Physical D 0 (fun k => averaged D μ (E k)) :=
  physical D 0 (averaged_povm D hd he)

theorem averaged_law [IsFiniteMeasure μ] (hd : Regular D) (B : End) (x y : D.Reduced) :
    ⟪x,D.observable 0 (averaged D μ B) y⟫_ℂ = ∫ t, ⟪D.read t x,B (D.read t y)⟫_ℂ ∂μ := by
  rw [observable_inner,averaged_inner D hd]
  simp only [D.read_transport]

#print axioms averaged_inner
#print axioms averaged_positive
#print axioms averaged_povm
#print axioms averaged_physical
#print axioms averaged_law

end ADM.Quantum.Osgood.Pair.History
