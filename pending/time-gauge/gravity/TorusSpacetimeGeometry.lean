import TorusSpacetimeCommutator

/-! # Levi-Civita coefficients from the real spacetime line element
and derivatives in the covering coordinates -/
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

def metric (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (p : Point) (i j : Axis) :=
  Homogeneous.line b (γ τ) p (frame b (γ τ) p i) (frame b (γ τ) p j)

def inverse (u : Atlas s c) (γ : ℝ → State) (τ : ℝ) (p : Point) : Axis → Axis → ℝ
  | none,none => -1
  | some i,some j => eval p ((g (u.z (γ τ))).b i j)
  | _,_ => 0

theorem inverse_eq (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (p : Point) (i j : Axis) :
    inverse u γ τ p i j = eval p ((leaf b (γ τ)).inverse i j) := by
  cases i <;> cases j <;> simp [inverse,Leaf.inverse,leaf]

theorem inverse_metric (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (p : Point) (i j : Axis) :
    (∑ k, inverse u γ τ p i k * metric b γ τ p k j) = if i = j then 1 else 0 := by
  let f := leaf b (γ τ)
  have e (i j : I) : (∑ k, f.m.b i k * f.m.q k j) = delta i j :=
    congrFun (congrFun f.m.inverse i) j
  simp only [inverse_eq b,metric,metric_components,← map_mul,← map_sum]
  cases i <;> cases j
  · simp [Fintype.sum_option,Leaf.inverse,Leaf.metric]
  · simp [Fintype.sum_option,Leaf.inverse,Leaf.metric]
  · simp [Fintype.sum_option,Leaf.inverse,Leaf.metric]
  · rename_i i j
    simp only [Fintype.sum_option,Leaf.inverse,Leaf.metric,zero_mul,zero_add]
    rw [e]
    simp [delta]

/-- Ordinary directional derivatives of the moving-frame metric coefficients. -/
def dMetric (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (p : Point) (i j k : Axis) :=
  along (frame b (γ τ) p i) p (fun t x => metric b γ (τ+t) x j k)

def koszulForm (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (p : Point) (i j k : Axis) :=
  dMetric b γ τ p i j k + dMetric b γ τ p j k i - dMetric b γ τ p k i j +
  bracketPair b γ τ p i j k - bracketPair b γ τ p j k i + bracketPair b γ τ p k i j

/-- Γᵏᵢⱼ = gᵏˡ g(∇_{eᵢ}eⱼ,eₗ). No momentum or extrinsic-curvature input. -/
def connection (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (p : Point) (k i j : Axis) :=
  ∑ l, inverse u γ τ p k l * (1/2 * koszulForm b γ τ p i j l)

theorem koszulForm_eq (h : ADMAt b γ τ) (p : Point) (i j k : Axis) :
    koszulForm b γ τ p i j k = eval p (twice (path b γ τ) i j k) := by
  simp only [koszulForm,dMetric,metric,metric_along h,bracketPair_eq h,twice,
    map_add,map_sub,start]

theorem connection_eq (h : ADMAt b γ τ) (p : Point) (k i j : Axis) :
    connection b γ τ p k i j = eval p (lc (path b γ τ) k i j) := by
  simp only [connection,inverse_eq b,koszulForm_eq h,lc,start,map_sum,map_mul,
    show eval p (half R) = 1/2 from rfl]

theorem connection_derivative (h : ∀ᶠ t in 𝓝 τ, ADMAt b γ t) (p : Point) (i j k l : Axis) :
    along (frame b (γ τ) p i) p (fun t x => connection b γ (τ+t) x k j l) =
      eval p (eD (path b γ τ 0) i (fun t => coefficients b γ τ t k j l)) := by
  rw [← connection_along h p i j k l,along,along]
  apply Filter.EventuallyEq.deriv_eq
  have ht : Tendsto (fun t : ℝ => τ+t*(frame b (γ τ) p i).1) (𝓝 0) (𝓝 τ) := by
    simpa only [zero_mul,add_zero] using
      (show ContinuousAt (fun t : ℝ => τ+t*(frame b (γ τ) p i).1) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually h] with t hr
  exact connection_eq hr _ k j l

end Geometry

#print axioms Geometry.inverse_metric
#print axioms Geometry.connection_eq
#print axioms Geometry.connection_derivative

end ADM.Quantum.TorusAtlas.Spacetime
