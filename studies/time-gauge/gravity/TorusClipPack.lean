import TorusClipShape

/-! # Bounded chart coordinates for arbitrary countable labels -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}

def bound (ha : 0 < a) (x : Slots) : Coord :=
  (fun i => single a (x.1 i), BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i => pair a (x.2 (site i)) i.2.2) a
    (fun i => by rw [Real.norm_eq_abs]; exact pair_le ha _ _))

theorem bound_hom (ha : 0 < a) (x : Slots) (i : Fin 5) :
    (bound ha x).1 i = single a (x.1 i) := rfl

theorem bound_wave (ha : 0 < a) (x : Slots) (i : Index) :
    (bound ha x).2 i = pair a (x.2 (site i)) i.2.2 := rfl

theorem bounds (ha : 0 < a) (x : Slots) :
    ‖(bound ha x).1‖ ≤ a ∧ ‖(bound ha x).2‖ ≤ a := by
  constructor
  · rw [pi_norm_le_iff_of_nonneg ha.le]
    intro i
    rw [Real.norm_eq_abs]
    exact single_le ha _
  · apply (BoundedContinuousFunction.norm_le ha.le).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact pair_le ha _ _

@[simp] theorem bound_zero (ha : 0 < a) : bound ha 0 = 0 := by
  refine Prod.ext (funext fun i => single_zero _) ?_
  ext i
  exact congrFun (pair_zero a) i.2.2

theorem domain_bound (ha : 0 < a) {r : ℝ} (hr : |r-s| ≤ a) (x p : Slots) :
    (r,bound ha x,bound ha p) ∈ domain s a :=
  domain_iff.mpr ⟨hr,bounds ha x,bounds ha p⟩

#print axioms bounds
#print axioms domain_bound

end ADM.Quantum.TorusAtlas.Clip
