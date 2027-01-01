import TorusGravitonHistory

/-! # Relabeling the clock and transporting its sampling law -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.History
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 200000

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

variable {φ : ℝ → ℝ}

/-- τ is the new parameter and φ τ the old launch-relative log scale.
Continuity alone suffices for this pullback of the reduced dynamics. -/
def reindex (hc : Continuous φ) : Dynamics Hilbert where
  U r t := D.U (φ r) (φ t)
  self _ := D.self _
  comp _ _ _ := D.comp _ _ _
  joint := D.joint.comp ((hc.comp continuous_fst).prodMk
    ((hc.comp (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))

def compare (hc : Continuous φ) : D.Reduced ≃ₗᵢ[ℂ] (reindex D hc).Reduced :=
  (D.read (φ 0)).trans ((reindex D hc).read 0).symm

theorem compare_read (hc : Continuous φ) (z : D.Reduced) (τ : ℝ) :
    (reindex D hc).read τ (compare D hc z) = D.read (φ τ) z := by
  rw [← (reindex D hc).read_transport 0 τ,compare,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact D.read_transport _ _ _

theorem compare_observable (hc : Continuous φ) (z : D.Reduced) (τ : ℝ) (K : End) :
    (reindex D hc).observable τ K (compare D hc z) =
      compare D hc (D.observable (φ τ) K z) := by
  apply ((reindex D hc).read τ).injective
  rw [Dynamics.read_observable,compare_read,compare_read,D.read_observable]

/-- Express the new parameter in old units, leaving the detector display unchanged. -/
def inOldUnits (φ : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (φ x.1,x.2)

theorem reindex_likelihood (hc : Continuous φ) (out : Fin n → ℝ)
    (E : Fin n → End) (z : D.Reduced) (B : Set (ℝ × ℝ)) (τ : ℝ) :
    (result (reindex D hc) out E (compare D hc z)).likelihood (inOldUnits φ ⁻¹' B) τ =
      (result D out E z).likelihood B (φ τ) := by
  simp only [Experiment.likelihood,Experiment.sectionAt,result,Set.indicator,
    Set.mem_preimage,inOldUnits,compare_read]
  rfl

theorem Experiment.transport [IsProbabilityMeasure μ] (hc : Continuous φ)
    {q q' : Experiment} (v : q.Valid) (v' : q'.Valid)
    (e : ∀ B τ, q'.likelihood (inOldUnits φ ⁻¹' B) τ = q.likelihood B (φ τ)) :
    (q'.joint μ).map (inOldUnits φ) = q.joint (μ.map φ) := by
  have hF : Measurable (inOldUnits φ) :=
    (hc.measurable.comp measurable_fst).prodMk measurable_snd
  apply Measure.ext
  intro B hb
  rw [Measure.map_apply hF hb,v'.joint_apply (hF hb),v.joint_apply hb,
    integral_map hc.aemeasurable (v.measurable hb).aestronglyMeasurable]
  exact congrArg ENNReal.ofReal (integral_congr_ae (ae_of_all _ (e B)))

theorem compare_joint [IsProbabilityMeasure μ] (hc : Continuous φ)
    (out : Fin n → ℝ) (he : Sample.IsPOVM E) {z : D.Reduced} (hz : ‖z‖ = 1) :
    ((result (reindex D hc) out E (compare D hc z)).joint μ).map (inOldUnits φ) =
      (result D out E z).joint (μ.map φ) :=
  Experiment.transport hc (valid_result D out he hz) (valid_result _ out he
    (((compare D hc).norm_map z).trans hz)) (reindex_likelihood D hc out E z)

/-- An actual clipped-vacuum history and detector after a coordinate change.
Only the hypothesis on the pushforward of the scale sampling distribution
keeps the original uniform prior. -/
theorem law_reindexed [IsProbabilityMeasure μ] (hc : Continuous φ) (hm : μ.map φ = uniform a)
    (p : Sample.Reads a A (state β ρ w)) (hh : 0 < h) :
    ((result (reindex (flow β ρ w h) hc) (grid a h) (meter A h)
       (compare (flow β ρ w h) hc (launch β ρ w h))).joint μ).map (inOldUnits φ) =
      law β ρ w A h := by
  have e := compare_joint (flow β ρ w h) (μ:=μ) hc (grid a h)
    (p.valid h hh) (launch_unit β ρ w h)
  rw [hm] at e
  exact e

#print axioms compare_read
#print axioms compare_observable
#print axioms compare_joint
#print axioms law_reindexed

end ADM.Quantum.Osgood.Pair.History
