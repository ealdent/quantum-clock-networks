import TorusSpacetimeBracket
import TorusSpacetimeDirections
import TorusSpacetimeEinstein

/-! # Every derivative used in the geometric formula is an actual derivative -/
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


def entry (v : Tangent) : Axis → ℝ
  | none => v.1
  | some i => v.2 i

/-- Differentiating on the cover against the frame vector frozen at an event. -/
def along (v : Tangent) (p : Point) (x : ℝ → Point → ℝ) : ℝ :=
  deriv (fun t : ℝ => x (t*v.1) (p + t • v.2)) 0

theorem component_eq (b : Gauge u) (d : State) (p : Point) (i k : Axis) :
    entry (frame b d p i) k = eval p ((leaf b d).component k i) := by
  cases i <;> cases k <;>
    simp [entry,frame,axisTime,Leaf.component,delta,axis,leaf]

theorem metric_regular (h : ADMAt b γ τ) (i j : Axis) :
    Regular (path b γ τ 0) (fun t => (path b γ τ t).metric i j) := by
  cases i <;> cases j
  · exact Regular.of_jet _ (JetVariation.const _)
  · exact Regular.of_jet _ (JetVariation.const _)
  · exact Regular.of_jet _ (JetVariation.const _)
  · exact ⟨_,(evolution h).metric _ _⟩

theorem component_regular (h : ADMAt b γ τ) (i k : Axis) :
    Regular (path b γ τ 0) (fun t => (path b γ τ t).component k i) := by
  let F := path b γ τ
  have hX (i) : Regular (F 0) (fun t => (F t).X i) :=
    recenter (fun t => b.shift (γ t) i) _ (h.regular.shift i)
  have hU : Regular (F 0) (fun t => (F t).U) := by
    refine recenter (τ := τ) (fun t => (leaf b (γ t)).U) _ (fun p => ?_)
    exact (h.regular.lapse p).inv (right_ne_zero_of_mul (h.oriented p).ne)
  cases i <;> cases k
  · exact hU
  · rename_i k
    exact Regular.of_jet _ (JetVariation.neg (hU.mul (hX k)).at_jet)
  · exact Regular.of_jet _ (JetVariation.const _)
  · exact Regular.of_jet _ (JetVariation.const _)

theorem along_eq {y : Field} (h : Regular (path b γ τ 0) y) (p : Point) (i : Axis) :
    along (frame b (γ τ) p i) p (fun t x => eval x (y t)) =
      eval p (eD (path b γ τ 0) i y) := by
  rw [start] at h ⊢
  exact (frame_derivative h p i).deriv

theorem metric_along (h : ADMAt b γ τ) (p : Point) (i j k : Axis) :
    along (frame b (γ τ) p i) p (fun t x =>
      Homogeneous.line b (γ (τ+t)) x (frame b (γ (τ+t)) x j) (frame b (γ (τ+t)) x k)) =
      eval p (eD (path b γ τ 0) i (fun t => (path b γ τ t).metric j k)) := by
  simp only [metric_components]
  exact along_eq (metric_regular h j k) p i

theorem bracket_along (h : ADMAt b γ τ) (p : Point) (i j k : Axis) :
    along (frame b (γ τ) p i) p (fun t x => entry (frame b (γ (τ+t)) x j) k) -
    along (frame b (γ τ) p j) p (fun t x => entry (frame b (γ (τ+t)) x i) k) =
      ∑ l, eval p ((leaf b (γ τ)).bracket l i j) * entry (frame b (γ τ) p l) k := by
  simp only [component_eq]
  rw [show (fun t x => eval x ((leaf b (γ (τ+t))).component k j)) =
      (fun t x => eval x ((path b γ τ t).component k j)) from rfl,
    show (fun t x => eval x ((leaf b (γ (τ+t))).component k i)) =
      (fun t x => eval x ((path b γ τ t).component k i)) from rfl,
    along_eq (component_regular h j k),along_eq (component_regular h i k),← map_sub,
    Leaf.bracket_components,start,map_sum]
  simp only [map_mul]

theorem connection_along (h : ∀ᶠ t in 𝓝 τ, ADMAt b γ t) (p : Point) (i j k l : Axis) :
    along (frame b (γ τ) p i) p (fun t x => eval x (coefficients b γ τ t k j l)) =
      eval p (eD (path b γ τ 0) i (fun t => coefficients b γ τ t k j l)) :=
  along_eq (coefficients_regular h k j l) p i

#print axioms metric_along
#print axioms bracket_along
#print axioms connection_along

end ADM.Quantum.TorusAtlas.Spacetime
