import TorusSpacetimeEinstein
import TorusSpacetimeBasis

/-! # All timelike, mixed and spatial components of the Einstein equation -/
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


/-- Ricci contracted against any two tangent vectors using the dual frame
of the actual signed-lapse line element on the cover of ℝ × T³. -/
def tensor (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (p : Point) (v w : Tangent) :=
  ∑ i, ∑ j, coframe b (γ τ) p v i * coframe b (γ τ) p w j * eval p (Ricci b γ τ i j)

theorem line_components (b : Gauge u) (d : State) (p : Point) (v w : Tangent) :
    (∑ i, ∑ j, coframe b d p v i * coframe b d p w j * eval p ((leaf b d).metric i j)) =
      Homogeneous.line b d p v w := by
  have e := congrArg₂ (fun a b' => Homogeneous.line b d p a b') (resolve b d p v)
    (resolve b d p w)
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    mul_sum,metric_components] at e
  rw [sum_comm] at e
  exact Eq.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) e

/-- Einstein on arbitrary spacetime tangents, from the full canonical rates. -/
theorem einstein (h : ∀ᶠ r in 𝓝 τ, ADMAt b γ r) (p : Point) (v w : Tangent) :
    tensor b γ τ p v w = 3*c^2/16 * Homogeneous.line b (γ τ) p v w := by
  rw [← line_components,tensor,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [ricci_eq h,map_mul]
  have he : eval p (constR R (3*c^2/16)) = 3*c^2/16 := rfl
  rw [he]
  ring

/-- The reduced, smooth Hamilton equations suffice, including on an
arbitrary, possibly nonhomogeneous, constrained chart trajectory. -/
theorem of_rate (b : Gauge u)
    (h : ∀ᶠ r in 𝓝 τ, Ball s u.t (γ r) ∧ ContDiffAt ℝ ∞ γ r ∧
      LatticeExact.Vacuum c (u.z (γ r)) (u.W (γ r)) ∧
      ∃ v, HasDerivAt γ v r ∧ Rate u (γ r) v) (p : Point) (v w : Tangent) :
    tensor b γ τ p v w = 3*c^2/16 * Homogeneous.line b (γ τ) p v w := by
  apply einstein
  filter_upwards [h,eventually_eventually_nhds.mpr h] with r hr h'
  obtain ⟨hd,hg,_,V,hV,hR⟩ := hr
  exact adm_of_rate b hd hg hV (h'.mono fun _ e => e.2.2.1) hR

#print axioms line_components
#print axioms einstein
#print axioms of_rate

end ADM.Quantum.TorusAtlas.Spacetime
