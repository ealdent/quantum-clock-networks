import TorusSpacetimeRealJet
import TorusSpacetimeTensor

/-!
# Vacuum spacetime from smooth constrained trajectories in the full torus atlas

The curvature below is computed on the covering coordinates from the
actual ADM metric, inverse, signed orthogonal frame, and real derivatives.
The equations are conditional on a smooth trajectory on a time neighborhood.
They include all shift and spatial-derivative terms.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

variable {s c : ℝ} {u : Atlas s c} {d : State} {b : Gauge u}
  {γ : ℝ → State} {τ : ℝ}
open TorusMetric Homogeneous


namespace Geometry

/-- Rⁱⱼₖₗ are the frame components of
∇ₖ∇ₗeⱼ − ∇ₗ∇ₖeⱼ − ∇_{[eₖ,eₗ]}eⱼ. -/
def riemann (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (p : Point) (i j k l : Axis) :=
  let D := connection b γ τ p
  along (frame b (γ τ) p k) p (fun t x => connection b γ (τ+t) x i l j) -
  along (frame b (γ τ) p l) p (fun t x => connection b γ (τ+t) x i k j) +
  ∑ a, (D a l j * D i k a - D a k j * D i l a -
    coframe b (γ τ) p (commutator b γ τ p k l) a * D i a j)

/-- Ricci tensor on any two spacetime tangents at the event (τ,p). -/
def ricci (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (p : Point) (v w : Tangent) : ℝ :=
  ∑ i, ∑ j, coframe b (γ τ) p v i * coframe b (γ τ) p w j * ∑ k, riemann b γ τ p k i k j

theorem riemann_eq (h : ∀ᶠ t in 𝓝 τ, ADMAt b γ t) (p : Point) (i j k l : Axis) :
    riemann b γ τ p i j k l = eval p (Riemann b γ τ i j k l) := by
  have he (i j k : Axis) :
      connection b γ τ p i j k = eval p (coefficients b γ τ 0 i j k) := by
    rw [connection_eq h.self_of_nhds,coefficients,add_zero]
  simp only [riemann,connection_derivative h p k l i j,connection_derivative h p l k i j,
    he,bracket_at h.self_of_nhds,Riemann,curvature,map_sub,map_add,map_mul,map_sum,start]

theorem ricci_eq (h : ∀ᶠ t in 𝓝 τ, ADMAt b γ t) (p : Point) (v w : Tangent) :
    ricci b γ τ p v w = tensor b γ τ p v w := by
  simp only [ricci,riemann_eq h,tensor,Ricci,map_sum]

/-- Einstein's equation on the entire tangent space from an actual
constrained smooth ADM trajectory, without spatial symmetry assumptions. -/
theorem einstein (h : ∀ᶠ r in 𝓝 τ, ADMAt b γ r) (p : Point) (v w : Tangent) :
    ricci b γ τ p v w = 3*c^2/16 * Homogeneous.line b (γ τ) p v w :=
  (ricci_eq h p v w).trans (Spacetime.einstein h p v w)

/-- The reduced Hamilton equations of the infinite atlas, tested in every
mode, give the four-dimensional vacuum equation at each interior time. -/
theorem of_rate (b : Gauge u)
    (h : ∀ᶠ r in 𝓝 τ, Ball s u.t (γ r) ∧ ContDiffAt ℝ ∞ γ r ∧
      LatticeExact.Vacuum c (u.z (γ r)) (u.W (γ r)) ∧
      ∃ v, HasDerivAt γ v r ∧ Rate u (γ r) v) (p : Point) (v w : Tangent) :
    ricci b γ τ p v w = 3*c^2/16 * Homogeneous.line b (γ τ) p v w := by
  apply einstein
  filter_upwards [h,eventually_eventually_nhds.mpr h] with r hr h'
  obtain ⟨hd,hg,_,V,hV,hR⟩ := hr
  exact adm_of_rate b hd hg hV (h'.mono fun _ e => e.2.2.1) hR

/-- In the atlas ball, the only residual vacuum constraints are the three
translation charges. This version uses them in place of the ADM constraints. -/
theorem of_charge (b : Gauge u)
    (h : ∀ᶠ r in 𝓝 τ, Ball s u.t (γ r) ∧ ContDiffAt ℝ ∞ γ r ∧
      u.charge (γ r) = 0 ∧ ∃ v, HasDerivAt γ v r ∧ Rate u (γ r) v)
    (p : Point) (v w : Tangent) :
    ricci b γ τ p v w = 3*c^2/16 * Homogeneous.line b (γ τ) p v w := by
  apply of_rate
  filter_upwards [h] with r hr
  exact ⟨hr.1,hr.2.1,(u.vacuum_iff hr.1).mpr hr.2.2.1,hr.2.2.2⟩

/-- The existing homogeneous solutions give a nonempty application,
allowing all five shear directions and running on an open interval. -/
theorem homogeneous (b : Gauge u) {ε : ℝ} (h : Trajectory u d ε γ)
    (ht : τ ∈ Ioo (-ε) ε) (p : Point) (v w : Tangent) :
    ricci b γ τ p v w = 3*c^2/16 * Homogeneous.line b (γ τ) p v w := by
  apply einstein
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact h.adm b hr

end Geometry

#print axioms Geometry.of_charge
#print axioms Geometry.homogeneous
#print axioms Geometry.riemann_eq
#print axioms Geometry.einstein
#print axioms Geometry.of_rate

end ADM.Quantum.TorusAtlas.Spacetime
