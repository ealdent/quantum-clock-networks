import TorusClipLabels

/-! # All unaltered small displacements survive saturation -/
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
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open LatticeCharge (idx)

def slots (x : Coord) : Slots := (x.1,fun i k => x.2 (idx i k))

def interior (a : ℝ) (v : Slots) : Prop :=
  (∀ g, (v.1 g)^2 ≤ a^2/4) ∧ (∀ j, sqLength (v.2 j) ≤ a^2/4)

theorem inner_slots {x : Coord} (hx : ‖x‖ ≤ a/4) : interior a (slots x) := by
  have eq : ∀ i : Index, (x.2 i)^2 ≤ (a/4)^2 := by
    intro i
    have h := (x.2.norm_coe_le_norm i).trans ((norm_snd_le _).trans hx)
    rw [Real.norm_eq_abs] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  constructor
  · intro g
    have h := (norm_le_pi_norm x.1 g).trans ((norm_fst_le _).trans hx)
    rw [Real.norm_eq_abs] at h
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h'
    change (x.1 g)^2 ≤ a^2/4
    nlinarith [sq_nonneg a]
  · intro j
    change (x.2 (idx j 0))^2 + (x.2 (idx j 1))^2 ≤ a^2/4
    nlinarith [eq (idx j 0),eq (idx j 1),sq_nonneg a]

theorem unchanged (ha : 0 < a) {v : Slots} (hv : interior a v) :
    slots (bound ha v) = v := by
  refine Prod.ext (funext fun g => identity_on ha (hv.1 g) _) ?_
  exact funext fun j => funext fun k => identity_on ha (hv.2 j) _

theorem slots_injective : Function.Injective slots := by
  intro x y h
  refine Prod.ext (congrArg (fun v : Slots => v.1) h) ?_
  ext i
  exact congrArg (fun v : Slots => v.2 (site i) i.2.2) h

theorem small_identity (ha : 0 < a) {x : Coord} (hx : ‖x‖ ≤ a/4) :
    bound ha (slots x) = x := slots_injective (unchanged ha (inner_slots hx))

#print axioms inner_slots
#print axioms unchanged
#print axioms small_identity

end ADM.Quantum.TorusAtlas.Clip
