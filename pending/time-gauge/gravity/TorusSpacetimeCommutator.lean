import TorusSpacetimeMoving

/-! # The real vector bracket on the covering coordinates -/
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

/-- Coordinate derivative of one moving vector against another, frozen
only at the event where the derivative is evaluated. -/
def change (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (p : Point) (i j k : Axis) :=
  along (frame b (γ τ) p i) p (fun t x => entry (frame b (γ (τ+t)) x j) k)

/-- [eᵢ,eⱼ] in the (time, spatial) covering coordinates. -/
def commutator (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (p : Point) (i j : Axis) : Tangent :=
  (change b γ τ p i j none - change b γ τ p j i none,
    fun k => change b γ τ p i j (some k) - change b γ τ p j i (some k))

theorem commutator_eq (h : ADMAt b γ τ) (p : Point) (i j : Axis) :
    commutator b γ τ p i j =
      ∑ k, eval p ((leaf b (γ τ)).bracket k i j) • frame b (γ τ) p k := by
  ext k
  · rw [Prod.fst_sum]
    simpa only [entry,Prod.smul_fst,smul_eq_mul] using bracket_along h p i j none
  · rw [Prod.snd_sum,sum_apply]
    simpa only [entry,Prod.smul_snd,Pi.smul_apply,smul_eq_mul] using
      bracket_along h p i j (some k)

def dual (b : Gauge u) (d : State) (p : Point) : Axis → Tangent →ₗ[ℝ] ℝ
  | none => eval p (b.N d) • LinearMap.fst ℝ ℝ Point
  | some k => (LinearMap.proj k).comp (Homogeneous.spatial b d p)

theorem dual_eq (b : Gauge u) (d : State) (p : Point) (k : Axis) (v : Tangent) :
    dual b d p k v = coframe b d p v k := by cases k <;> rfl

theorem bracket_at (h : ADMAt b γ τ) (p : Point) (k i j : Axis) :
    coframe b (γ τ) p (commutator b γ τ p i j) k =
      eval p ((leaf b (γ τ)).bracket k i j) := by
  rw [← dual_eq,commutator_eq h,map_sum]
  simp [map_smul,dual_eq,coframe_frame]

def bracketPair (b : Gauge u) (γ : ℝ → State) (τ : ℝ) (p : Point) (i j k : Axis) :=
  Homogeneous.line b (γ τ) p (commutator b γ τ p i j) (frame b (γ τ) p k)

theorem bracketPair_eq (h : ADMAt b γ τ) (p : Point) (i j k : Axis) :
    bracketPair b γ τ p i j k =
      eval p ((leaf b (γ τ)).lower (leaf b (γ τ)).bracket i j k) := by
  simp only [bracketPair,commutator_eq h,map_sum,LinearMap.sum_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul,metric_components,Leaf.lower,map_mul]

end Geometry

#print axioms Geometry.commutator_eq
#print axioms Geometry.bracket_at
#print axioms Geometry.bracketPair_eq

end ADM.Quantum.TorusAtlas.Spacetime
