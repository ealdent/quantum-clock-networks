import HorizontalGaugeAdvection
import HorizontalGaugeRigid
import HorizontalGaugeSample
import HorizontalGaugeForm
import HorizontalGaugePlots
import HorizontalGaugeWeak
import HorizontalGaugeDyadic
import HorizontalGaugeCanonical
import HorizontalGaugeOrbit

/-! # Spatial, geometric and kinetic tests for a nonvertical normal action

A sequence of positive classical responses and the actual Hilbert
transport identity suffice. The domain only needs to contain all smooth
vectors of one closed support space, and no action on a recovered
density by either normal is prescribed.

The imported one-lapse test Primitive.no_local instead uses only
primitive bounded averages on a small probe subspace. It does not
assume a spatial bracket or a pair of Hamiltonians. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {d : Shell.Data Ω E} {k : ℕ} {B : Ω → ℝ}
    {h : (d.blocks k).Observed μ B}
    {I : ℕ → Type} [∀ n, Fintype (I n)]
    {P : Disk.Plots (Lp ℂ 2 μ)} {D K : Submodule ℂ (Lp ℂ 2 μ)}

/-- A barrier for one fixed lapse pair. The candidate commutator is
tested only on a countable family and may be interpreted as a form.
The regulator limit is taken at each fixed test, with no exchange
of the high-frequency and regulator limits. -/
theorem no_match
    (x : D) (hx : x.val ≠ 0) (A : Blocks.Approx h x.val I)
    (hd : Dense (D : Set (Lp ℂ 2 μ)))
    (hc : ∀ y ∈ K, Disk.Smooth P y → y ∈ D)
    (hk : IsClosed (K : Set (Lp ℂ 2 μ))) (hv : ∀ j, h.op j x.val ∈ K)
    (hu : Disk.Uniform P (fun j : ℕ => (2:ℂ)^j • h.op j x.val))
    (H L : D →ₗ[ℂ] Lp ℂ 2 μ)
    (hH : ∀ a b : D, ⟪H a,b.val⟫_ℂ = ⟪a.val,H b⟫_ℂ)
    (hL : ∀ a b : D, ⟪L a,b.val⟫_ℂ = ⟪a.val,L b⟫_ℂ)
    (scale : ℂ) :
    ¬ ∀ j, ∀ y : D, y.val = h.op j x.val →
      Tendsto (A.spatial j) atTop
        (𝓝 (scale * (⟪H y,L x⟫_ℂ - ⟪L y,H x⟫_ℂ))) := by
  intro hs
  have hf := Blocks.family_of_plots (h:=h) (x:=x.val) Shell.geometric hc hk hv hu
  obtain ⟨C,hC,he⟩ := Blocks.no_normal x hx A Shell.geometric hd hf H L hH hL scale
  obtain ⟨j,y,hy,hj⟩ := he.exists
  have ht := ((hs j y hy).sub_const (scale * (⟪H y,L x⟫_ℂ - ⟪L y,H x⟫_ℂ))).norm
  exact hC.not_ge (by simpa using ge_of_tendsto ht hj)

#print axioms no_match
#print axioms Angular.recover
#print axioms Material.mismatch
#print axioms Shell.Moments.regular
#print axioms Blocks.Approx.graph_cost
#print axioms Blocks.no_normal
#print axioms Tail.Typical.restored
#print axioms Tail.singular
#print axioms Tail.density_derivative
#print axioms Tail.Screens.freeze
#print axioms Canonical.forced_zero
#print axioms Kinetic.Formula.response
#print axioms Kinetic.Observations.no_vector
#print axioms Kinetic.Observations.no_bounded
#print axioms Kinetic.Bounded.Leading.read
#print axioms Kinetic.Bounded.Realizes.waves
#print axioms Kinetic.Bounded.Expr.double
#print axioms Kinetic.Bounded.Experiment.no_form
#print axioms Kinetic.Bounded.MetricLaw.no_lapse
#print axioms Kinetic.Bounded.Patch.Localized.waves
#print axioms Kinetic.Bounded.Patch.no_stencil
#print axioms Kinetic.Bounded.Primitive.no_local
end ADM.MovingGauge.Horizontal
