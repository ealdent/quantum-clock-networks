import TorusGravitonEdgeQuietTests
import TorusGravitonEdgeQuietCost
import TorusGravitonEdgeRead

/-! # A classically vanishing preparation with informative pair phases -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels)
open AntiWick.Infinite.Occupation (ModeBound)
open Sample (Hilbert)

set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a x t h C M ε η δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N : ℕ}
  {y : Hilbert} {f : Labels → ℝ} {U : Set Labels}

/-- The 24-site physical input gives the same classical point at every
launch and readout offset. The classical test may break translation symmetry. -/
theorem quiet_input (w : Window u a) (ρ : TorusQuantum.Width)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (hp : ContinuousAt f 0) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        |Packet.husimi (travel β ρ w h x (input (cap h)) t) h f - f 0| < ε := by
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),quiet_husimi w ρ hf hb hp hε]
    with h ha he β hm x t hx ht
  exact he β hm _ (cap_budget ha.1 ha.2) _ (prepared _).unit (prepared _).bound x t hx ht

/-- A fixed classical test collapses to f(0) on exactly the same state on
which the resolution-dependent joint measurement recovers all three
parameters. The risk bound is uniform on compact off-diagonal true sets. -/
theorem quiet_endpoints (w : Window u a) (ρ : TorusQuantum.Width)
    {K P : Set Parameters}
    (hK : IsCompact K) (hn : ∀ p ∈ K, p.1 ≠ 0) (hP : IsCompact P) (hsub : P ⊆ K)
    (ha : ∀ p ∈ P, p.2.1 ≠ p.2.2)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (hp : ContinuousAt f 0)
    (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a → (scale s c,x,t) ∈ P →
        |Packet.husimi (travel β ρ w h x (input (cap h)) t) h f - f 0| < η ∧
        risk β ρ w h x t (cap h) (Finset.univ.filter fun o =>
          ε ≤ dist (estimate K (cap h) o) (scale s c,x,t)) < δ := by
  filter_upwards [quiet_input w ρ hf hb hp hη,ordered_endpoints w ρ hK hn hP hsub ha hε hδ]
    with h hq he β hm x t hx ht hxt
  exact ⟨hq β hm x t hx ht,he β hm x t hx ht hxt⟩

#print axioms quiet_input
#print axioms quiet_endpoints

end ADM.Quantum.Osgood.Pair.Edge
