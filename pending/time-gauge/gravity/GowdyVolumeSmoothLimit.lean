import GowdyVolumeSmoothControl

/-! # Limits of speeds and actions on compact log-area intervals

The limit speed obeys the same growth and monotonicity bounds.
Its primitive is a convex action with locally Lipschitz derivative.
-/

noncomputable section
namespace ADM.Gowdy.VolumeSmooth
open Filter Set VolumeProp VolumeConvex
open VolumePhase (μ action)
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open VolumeFloor (primitive)
open TopologicalSpace

structure Limit (D : ℝ) (G : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  regular : Controlled D g
  uniform : TendstoLocallyUniformly G g atTop
  action_uniform : TendstoLocallyUniformly (fun i => primitive (G i)) (primitive g) atTop

variable {D x y : ℝ} {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ}

theorem of_pointwise (hG : ∀ i, Controlled D (G i))
    (ht : ∀ t, Tendsto (fun i => G i t) atTop (𝓝 (g t))) : Limit D G g := by
  have hh := closed hG ht
  have hu := VolumeLimit.locally (control hG) ht
  exact ⟨hh, hu, VolumeFloor.primitive_uniform
    (fun i => (hG i).continuous) hh.continuous hu⟩

theorem compact_speed (hG : ∀ i, Controlled D (G i)) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ Limit D (G ∘ φ) g := by
  let K (j : ℕ) := Icc (0:ℝ) (Real.exp (2 * max (denseSeq ℝ j) 0) * D)
  letI : ∀ j : ℕ, CompactSpace ↥(K j) := fun _ =>
    isCompact_iff_compactSpace.mp isCompact_Icc
  let v : ℕ → ∀ j : ℕ, ↥(K j) := fun i j => ⟨G i (denseSeq ℝ j),
    (hG i).nonneg _, (hG i).upper _⟩
  obtain ⟨y,φ,hφ,hy⟩ := CompactSpace.tendsto_subseq v
  have hc (j : ℕ) : CauchySeq (fun i => G (φ i) (denseSeq ℝ j)) := by
    have ht := continuous_subtype_val.tendsto (y j)
    exact (ht.comp (tendsto_pi_nhds.mp hy j)).cauchySeq
  choose g hg using fun t =>
    cauchySeq_tendsto_of_complete (VolumeLimit.all_cauchy (control hG) hc t)
  exact ⟨φ, g, hφ, of_pointwise (fun i => hG (φ i)) hg⟩

theorem compact_eventually (hG : ∀ᶠ i in atTop, Controlled D (G i)) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ Limit D (G ∘ φ) g := by
  obtain ⟨r, hr⟩ := eventually_atTop.1 hG
  let ψ : ℕ → ℕ := fun i => r+i
  have hψ : StrictMono ψ := fun _ _ hij => Nat.add_lt_add_left hij _
  have hh : ∀ i, Controlled D ((G ∘ ψ) i) := fun i => hr (r+i) (Nat.le_add_right _ _)
  obtain ⟨φ, g, hφ, hg⟩ := compact_speed hh
  exact ⟨ψ ∘ φ, g, hψ.comp hφ, hg⟩

private theorem locally_along (h : TendstoLocallyUniformly G g atTop)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : TendstoLocallyUniformly (G ∘ φ) g atTop := by
  refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε x => ?_
  obtain ⟨S, hS, he⟩ := Metric.tendstoLocallyUniformly_iff.mp h ε hε x
  exact ⟨S, hS, hφ.tendsto_atTop.eventually he⟩

namespace Limit

variable (h : Limit D G g)
include h

theorem pointwise (t : ℝ) : Tendsto (fun i => G i t) atTop (𝓝 (g t)) :=
  h.uniform.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)

theorem action_pointwise (t : ℝ) :
    Tendsto (fun i => primitive (G i) t) atTop (𝓝 (primitive g t)) :=
  h.action_uniform.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)

theorem along {φ : ℕ → ℕ} (hφ : StrictMono φ) : Limit D (G ∘ φ) g :=
  ⟨h.regular, locally_along h.uniform hφ, locally_along h.action_uniform hφ⟩

theorem continuous : Continuous g := h.regular.continuous

theorem lip : LocallyLipschitz g := h.regular.lip

theorem mono : Monotone g := h.regular.mono

theorem nonneg (t : ℝ) : 0 ≤ g t := h.regular.nonneg t

theorem initial : g 0 ≤ D := h.regular.initial

theorem growth (hxy : x ≤ y) : g y ≤ Real.exp (2 * (y-x)) * g x :=
  h.regular.growth hxy

theorem upper (t : ℝ) : g t ≤ Real.exp (2 * max t 0) * D := h.regular.upper t

theorem derivative (t : ℝ) : HasDerivAt (primitive g) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (h.continuous.intervalIntegrable 0 t)
    h.continuous.stronglyMeasurable.stronglyMeasurableAtFilter h.continuous.continuousAt

theorem deriv_eq : deriv (primitive g) = g := funext fun t => (h.derivative t).deriv

theorem differentiable : Differentiable ℝ (primitive g) :=
  fun t => (h.derivative t).differentiableAt

theorem smooth : ContDiff ℝ 1 (primitive g) :=
  contDiff_one_iff_deriv.mpr ⟨h.differentiable, by rw [h.deriv_eq]; exact h.continuous⟩

theorem convex : ConvexOn ℝ univ (primitive g) :=
  Monotone.convexOn_univ_of_deriv h.differentiable (by rw [h.deriv_eq]; exact h.mono)

end Limit

#print axioms Limit
#print axioms Limit.regular
#print axioms Limit.uniform
#print axioms Limit.action_uniform
#print axioms of_pointwise
#print axioms compact_speed
#print axioms compact_eventually
#print axioms Limit.pointwise
#print axioms Limit.action_pointwise
#print axioms Limit.along
#print axioms Limit.continuous
#print axioms Limit.lip
#print axioms Limit.mono
#print axioms Limit.nonneg
#print axioms Limit.initial
#print axioms Limit.growth
#print axioms Limit.upper
#print axioms Limit.derivative
#print axioms Limit.deriv_eq
#print axioms Limit.differentiable
#print axioms Limit.smooth
#print axioms Limit.convex

end ADM.Gowdy.VolumeSmooth
