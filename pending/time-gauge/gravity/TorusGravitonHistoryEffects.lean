import TorusGravitonHistoryBase

/-! # Gauge-invariant physical measurements at a fixed clock slice -/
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

/-- Kinematical translation symmetry, descent and the normalized positive
finite measurement on the averaged Hilbert quotient. -/
structure Physical (t : ℝ) (E : Fin n → End) : Prop where
  commutes : ∀ k d x, D.lifted t (E k) (D.W d x) = D.W d (D.lifted t (E k) x)
  descends : ∀ k x, D.observable t (E k) (D.classOf x) =
    D.classOf (D.applyTest t (E k) x)
  selfadjoint : ∀ k, IsSelfAdjoint (D.observable t (E k))
  positive : ∀ k (z : D.Reduced), 0 ≤ (⟪z,D.observable t (E k) z⟫_ℂ).re
  total : ∑ k, D.observable t (E k) = 1

theorem observable_inner (t : ℝ) (K : End) (x y : D.Reduced) :
    ⟪x,D.observable t K y⟫_ℂ = ⟪D.read t x,K (D.read t y)⟫_ℂ := by
  rw [← (D.read t).inner_map_map,D.read_observable]

theorem physical (t : ℝ) (he : Sample.IsPOVM E) : Physical D t E where
  commutes _ := D.lifted_commutes _ _
  descends _ := D.observable_descends _ _
  selfadjoint k := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪D.observable t (E k) x,y⟫_ℂ = ⟪x,D.observable t (E k) y⟫_ℂ
    rw [← (D.read t).inner_map_map,← (D.read t).inner_map_map x,D.read_observable,
      D.read_observable]
    exact (he.selfadjoint k).isSymmetric _ _
  positive k z := by
    rw [observable_inner]
    exact he.positive k (D.read t z)
  total := by
    apply ContinuousLinearMap.ext
    intro z
    apply (D.read t).injective
    rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.one_apply,map_sum]
    simp only [D.read_observable]
    rw [← ContinuousLinearMap.sum_apply,he.total,ContinuousLinearMap.one_apply]

theorem measured (t : ℝ) (K : End) (x y : tests Hilbert) :
    (∫ d : ℝ, ⟪x.val,D.W d (D.lifted t K y.val)⟫_ℂ) =
      ⟪D.classOf x,D.observable t K (D.classOf y)⟫_ℂ := by
  rw [observable_inner,D.measured_average]

theorem slice_born (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h t : ℝ) (K : End) :
    (⟪launch β ρ w h,(flow β ρ w h).observable t K (launch β ρ w h)⟫_ℂ).re =
      Sample.ev (state β ρ w h t) K := by
  rw [observable_inner,read_launch]
  rfl

theorem slice_povm (p : Sample.Reads a A (state β ρ w)) (hh : 0 < h) (t : ℝ) :
    Physical (flow β ρ w h) t (Sample.measurement (A h) (Sample.resolution h)) :=
  physical _ t (p.valid h hh)

theorem slice_failure (p : Sample.Reads a A (state β ρ w)) (he : 0 < ε) :
    TendstoUniformlyOn (fun h t =>
      (⟪launch β ρ w h,(flow β ρ w h).observable t
        (Sample.event (A h) (Sample.resolution h) (Sample.bad a (Sample.resolution h) t ε))
        (launch β ρ w h)⟫_ℂ).re) (fun _ => 0) (𝓝[>] (0:ℝ)) (Icc (-a) a) := by
  simp only [slice_born]
  exact p.failure_uniform ε he

#print axioms physical
#print axioms measured
#print axioms slice_born
#print axioms slice_failure

end ADM.Quantum.Osgood.Pair.History
