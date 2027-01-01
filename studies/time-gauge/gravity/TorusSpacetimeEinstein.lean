import TorusSpacetimeNormal
import TorusSpacetimeMixed
import TorusSpacetimeConnection
import TorusSpacetimeRegular

/-! # Vacuum Einstein equation for an arbitrary smooth atlas solution

No existence of a nonhomogeneous solution is postulated. Only the reduced
Hamilton equations and vacuum constraints on an open interval are needed. -/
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


/-- The algebraic contraction using the ADM expressions for the connection.
This intermediate identity transforms the equations at one time. -/
theorem canonical_ric (h : ADMAt b γ τ) (i j : Axis) :
    let F := path b γ τ
    ric F i j = constR R (3*c^2/16) * (F 0).metric i j := by
  have hev := evolution h
  have hv : (path b γ τ 0).Vacuum (3*c^2/16) := by rw [start]; exact vacuum h
  dsimp only
  cases i <;> cases j
  · rw [normal hev hv,Leaf.metric]
    ring
  · simp only [mixed_left hv,Leaf.metric,mul_zero]
  · rename_i i
    have hG (k : I) := gamma_regular h (some k) (some k) (some i)
    simp only [mixed_right hev hv i hG,Leaf.metric,mul_zero]
  · exact spatial hev _ _

/-- Levi-Civita coefficients as a function of the relative time coordinate. -/
def coefficients (b : Gauge u) (γ : ℝ → State) (τ t : ℝ) : Symbols :=
  lc (path b γ (τ+t))

/-- Riemann curvature computed by differentiating the Levi-Civita
connection of the reconstructed spacetime metric. -/
def Riemann (b : Gauge u) (γ : ℝ → State) (τ : ℝ) :=
  curvature (path b γ τ 0) (coefficients b γ τ)

/-- Actual Ricci tensor components, time-normal and three spatial frame axes. -/
def Ricci (b : Gauge u) (γ : ℝ → State) (τ : ℝ) : Form :=
  fun i j => ∑ k, Riemann b γ τ k i k j

theorem coefficients_eq (h : ∀ᶠ r in 𝓝 τ, ADMAt b γ r) :
    ∀ᶠ t in 𝓝 (0:ℝ), coefficients b γ τ t = (path b γ τ t).gamma := by
  have ht : Tendsto (fun t => τ+t) (𝓝 0) (𝓝 τ) := by
    simpa only [add_zero] using
      (show ContinuousAt (fun t => τ+t) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually h] with t hr
  rw [coefficients,lc_eq (evolution hr),start]
  rfl

theorem coefficients_regular (h : ∀ᶠ r in 𝓝 τ, ADMAt b γ r) (k i j : Axis) :
    Regular (path b γ τ 0) (fun t => coefficients b γ τ t k i j) := by
  obtain ⟨v,hv⟩ := gamma_regular h.self_of_nhds k i j
  refine ⟨v,hv.congr ?_⟩
  filter_upwards [coefficients_eq h] with t ht
  exact congrArg (fun G => G k i j) ht.symm

/-- Local-in-time theorem. The neighborhood hypothesis is used essentially
when differentiating the Levi-Civita connection. -/
theorem ricci_eq (h : ∀ᶠ r in 𝓝 τ, ADMAt b γ r) (i j : Axis) :
    Ricci b γ τ i j = constR R (3*c^2/16) * (leaf b (γ τ)).metric i j := by
  have e : Ricci b γ τ i j = ric (path b γ τ) i j :=
    sum_congr rfl fun k _ => curvature_eq (coefficients_eq h) k i k j
  rw [e,canonical_ric h.self_of_nhds,start]

#print axioms canonical_ric
#print axioms coefficients_regular
#print axioms ricci_eq

end ADM.Quantum.TorusAtlas.Spacetime
