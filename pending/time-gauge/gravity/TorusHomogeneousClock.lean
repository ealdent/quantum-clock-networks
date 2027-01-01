import TorusHomogeneousRead

/-! # A quantitative local shear clock read directly from the moving metric -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open TorusMetric
variable {ε p : ℝ} {γ : ℝ → State} {j : Fin 5}

def signal (u : Atlas s c) (γ : ℝ → State) (j : Fin 5) (t : ℝ) :=
  reading j (u.q (γ t))

private def coordinate (j : Fin 5) : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (hIn.comp xIn)

theorem Trajectory.signal_deriv (h : Trajectory u d ε γ) (j : Fin 5)
    {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    HasDerivAt (signal u γ j) (u.velocity (γ t) (shearUnit j)) t := by
  have hv : HasDerivAt (fun r => (γ r).2.1.1 j) ((field u (γ t)).2.1.1 j) t :=
    (coordinate j).hasFDerivAt.comp_hasDerivAt t (h.ode t ht)
  rw [((h.rate ht).shear j).1] at hv
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact reading_exact (h.inside r hr) j

def initialSpeed (u : Atlas s c) (j : Fin 5) (p : ℝ) :=
  u.velocity (datum s j p) (shearUnit j)

structure Clock (u : Atlas s c) (j : Fin 5) (p ε : ℝ) (γ : ℝ → State) : Prop
    extends Trajectory u (datum s j p) ε γ where
  forward : 0 < initialSpeed u j p
  rates : ∀ t ∈ Ioo (-ε) ε, initialSpeed u j p / 2 ≤ u.velocity (γ t) (shearUnit j) ∧
    u.velocity (γ t) (shearUnit j) ≤ 2 * initialSpeed u j p

namespace Clock

variable (h : Clock u j p ε γ)
include h

theorem zero : signal u γ j 0 = 0 := by
  rw [signal,reading_exact (h.inside 0 h.start),h.initial,datum_eq]
  rfl

theorem bounds {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (-ε) ε) (ht₂ : t₂ ∈ Ioo (-ε) ε)
    (hle : t₁ ≤ t₂) :
    initialSpeed u j p / 2 * (t₂-t₁) ≤ signal u γ j t₂ - signal u γ j t₁ ∧
      signal u γ j t₂ - signal u γ j t₁ ≤ (2 * initialSpeed u j p) * (t₂-t₁) := by
  have hd := fun t (ht : t ∈ Ioo (-ε) ε) => h.signal_deriv j ht
  have hc : ContinuousOn (signal u γ j) (Ioo (-ε) ε) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ (signal u γ j) (interior (Ioo (-ε) ε)) :=
    fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  constructor
  · refine (convex_Ioo _ _).mul_sub_le_image_sub_of_le_deriv hc hf ?_ t₁ ht₁ t₂ ht₂ hle
    intro t ht
    rw [(hd _ (interior_subset ht)).deriv]
    exact (h.rates t (interior_subset ht)).1
  · refine (convex_Ioo _ _).image_sub_le_mul_sub_of_deriv_le hc hf ?_ t₁ ht₁ t₂ ht₂ hle
    intro t ht
    rw [(hd _ (interior_subset ht)).deriv]
    exact (h.rates t (interior_subset ht)).2

theorem strict : StrictMonoOn (signal u γ j) (Ioo (-ε) ε) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  exact sub_pos.mp ((mul_pos (half_pos h.forward) (sub_pos.mpr hlt)).trans_le
    (h.bounds ht₁ ht₂ hlt.le).1)

/-- Readings at distinct times cannot be identified by any residual torus
translation, even allowing a further common rescaling of the metric. -/
theorem no_alias {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (-ε) ε) (ht₂ : t₂ ∈ Ioo (-ε) ε)
    (hne : t₁ ≠ t₂) (v : Point) {a : ℝ} (ha : a ≠ 0) :
    u.q (γ t₁) ≠ a • LatticeChart.shifted v (u.q (γ t₂)) := by
  intro he
  apply hne
  apply h.strict.injOn ht₁ ht₂
  rw [signal,signal,he,reading_scale _ _ ha,reading_shift]

end Clock

#print axioms Trajectory.signal_deriv
#print axioms Clock.bounds
#print axioms Clock.no_alias

theorem Trajectory.clock (h : Trajectory u (datum s j p) ε γ)
    (hp : 0 < initialSpeed u j p) : ∃ δ : ℝ, Clock u j p δ γ := by
  let V : ℝ → ℝ := fun t => (field u (γ t)).2.1.1 j
  have hv : ContinuousAt V 0 := by
    have hf := (field_smooth (h.inside 0 h.start)).continuousAt.comp (h.ode 0 h.start).continuousAt
    exact (coordinate j).continuous.continuousAt.comp hf
  have he : V 0 = initialSpeed u j p := by
    unfold V
    rw [((h.rate h.start).shear j).1,h.initial]
    rfl
  have hsmall : ∀ᶠ t in 𝓝 (0:ℝ), V t ∈ Ioo (initialSpeed u j p / 2)
      (2 * initialSpeed u j p) := by
    exact hv.eventually (Ioo_mem_nhds (by rw [he]; linarith) (by rw [he]; linarith))
  obtain ⟨η,hη,hη'⟩ := Metric.mem_nhds_iff.mp hsmall
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at hη'
  let δ := min ε η
  have h' := h.smaller (lt_min h.pos hη) (min_le_left _ _)
  refine ⟨δ,h',hp,?_⟩
  intro t ht
  have ht' : V t ∈ Ioo (initialSpeed u j p / 2) (2 * initialSpeed u j p) :=
    hη' (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) ht)
  rw [← ((h'.rate ht).shear j).1]
  exact ⟨ht'.1.le,ht'.2.le⟩

/-- At arbitrarily small nonzero canonical momentum, the same open
trajectory works for every gauge in the atlas. -/
theorem clock_exists (u : Atlas s c) (j : Fin 5) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p ε : ℝ) (γ : ℝ → State), p ≠ 0 ∧ |p| < δ ∧ Clock u j p ε γ := by
  obtain ⟨p,hp,hs,hd,hv⟩ := small_kick u j hδ
  obtain ⟨_,γ,hγ⟩ := local_trajectory u hd (datum_pure _ _ _)
  obtain ⟨ε,h⟩ := hγ.clock hv
  exact ⟨p,ε,γ,hp,hs,h⟩

#print axioms clock_exists

end ADM.Quantum.TorusAtlas.Homogeneous
