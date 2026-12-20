import Formal.ClockWalkClockGraph

/-!
One fixed qubit experiment is equivalent to consistency for every independently chosen involution on any state space. Necessity already follows if only the transported density matrices agree.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} {M : E → Mat Bit} {n : ℕ}
variable {G : V → E → V → Prop}

def move (M : E → Mat Bit) (i : E) (z : Qubit) := M i *ᵥ z

def transport (M : E → Mat Bit) (i : E) (A : Mat Bit) := CycleProbe.changeBasis (M i) A

theorem involution (p : Probe M n) (i : E) : Function.Involutive (move M i) :=
  WalkProbe.cancel p i

theorem route (p : Probe M n) (u : List E) :
    read (move M) home u = act M (reduce u) home := by
  rw [← action (involution p)]
  generalize reduce u = v
  induction v with
  | nil => rfl
  | cons i v ih => rw [read,act,ih]; rfl

theorem transported (M : E → Mat Bit) (u : List E) :
    read (transport M) (ray home) u = ray (read (move M) home u) := by
  induction u with
  | nil => rfl
  | cons i v ih => rw [read,ih,read,transport,move,RayFrame.send]

theorem density (h : Fits G r (move M) home) : Fits G r (transport M) (ray home) := by
  obtain ⟨s,e,w⟩ := h
  refine ⟨ray ∘ s,congrArg ray e,fun x i y d => ?_⟩
  simp only [Function.comp_apply,w _ _ _ d,transport,move,RayFrame.send]

theorem necessary (p : Probe M n) (h : Fits G r (transport M) (ray home)) :
    Consistent G r := by
  obtain ⟨s,e,w⟩ := h
  intro x u v a b
  have d := (follow w a).symm.trans (follow w b)
  rw [e,transported,transported,route p,route p] at d
  exact (WalkProbe.rays p (clean u) (clean v)).mp d

theorem fixed (p : Probe M n) (c : Connected G r) :
    Fits G r (move M) home ↔ Consistent G r :=
  ⟨fun h => necessary p (density h),fun h => sufficient c h _ _ (involution p) _⟩

theorem projective (p : Probe M n) (c : Connected G r) :
    Fits G r (transport M) (ray home) ↔ Consistent G r :=
  ⟨necessary p,fun h => density ((fixed p c).mpr h)⟩

theorem universal (p : Probe M n) (c : Connected G r) :
    Fits G r (move M) home ↔ Free G r :=
  ⟨fun a => sufficient c ((fixed p c).mp a),fun h => h _ _ (involution p) _⟩

end ClockNetwork.WalkClock
