import GowdyVolumeEscapeConcentration

/-! # Crossings concentrate at the same slice without setwise convergence to its atom -/
noncomputable section
namespace ADM.Gowdy.VolumeEscape
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open scoped InnerProductSpace ENNReal
variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {A : ∀ i, Model (E i)} {X : ∀ i, Kin (E i)}
  {s : ι → ℝ} {a b l r ε D : ℝ}

/-- Every fixed crossing law concentrates at the localization slice.
Different thresholds may vary with the regulator inside a bounded set. -/
theorem concentrate (hg : Grows u s A) (hs : Tendsto s u atTop)
    (hk : Subcritical u s X) (hx : ∀ᶠ i in u, ‖X i‖ = 1) (hl : Localized u A X a)
    {c : ι → ℝ} (hc : ∀ᶠ i in u, c i ∈ Icc l r) {p q : ℝ} (hp : p < a) (hq : a < q) :
    Tendsto (fun i => ((crossing (A i) (c i)).μ (X i)).real (Ioc p q)) u (𝓝 1) := by
  have hu := hx.mono (fun _ hi => hi.le)
  have he := past hg hs hp hk hu hl.2 l
  have hf := future hg hs hq hk hu hl.1 r
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he.eventually_lt_const (half_pos hε),hf.eventually_lt_const (half_pos hε),
    hx,hc] with i h₁ h₂ hi hs'
  rw [real_between _ _ (hp.trans hq).le,hi,one_pow,Real.dist_eq,abs_lt]
  have hv := monotone_right (A i) (X i) p hs'.1
  have hw := monotone_volume (A i) (X i) q hs'.2
  constructor
  · linarith only [hv,hw,h₁,h₂]
  · linarith only [hε,sq_nonneg ‖right (c i) (slice (A i) p (X i))‖,
      below_nonneg (A i) (X i) q (c i)]

theorem collapse (hg : Grows u s A) (hs : Tendsto s u atTop)
    (hk : Subcritical u s X) (hx : ∀ᶠ i in u, ‖X i‖ = 1) (hl : Localized u A X a)
    (c : ℝ) {p q : ℝ} (hp : p < a) (hq : a < q) :
    Tendsto (fun i => ((crossing (A i) c).μ (X i)).real (Ioc p q)) u (𝓝 1) :=
  concentrate hg hs hk hx hl (c := fun _ => c)
    (Eventually.of_forall fun _ => (show c ∈ Icc c c from ⟨le_rfl,le_rfl⟩)) hp hq

/-- Each individual grid has zero probability at the limiting atom. -/
theorem no_setwise_dirac (u : Filter ι) [u.NeBot] (A : ∀ i, Model (E i)) (X : ∀ i, Kin (E i))
    (c a : ℝ) :
    ¬ Tendsto (fun i => ((crossing (A i) c).μ (X i)).real {a}) u (𝓝 1) := by
  simp only [measureReal_def,VolumeSpectral.Family.μ_singleton,ENNReal.toReal_zero]
  intro h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

#print axioms concentrate
#print axioms collapse
#print axioms no_setwise_dirac

end ADM.Gowdy.VolumeEscape
