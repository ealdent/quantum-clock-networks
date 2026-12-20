import Formal.ClockFreeClockSteps

/-!
A frame is a family of unitary matrices satisfying the edge equations. Its ratios are observable without choosing a frame at a preferred vertex.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FreeClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} [Fintype X] {M : E → Mat X} {T : V → Mat X}
variable {G : V → E → V → Prop}
open WalkClock


structure Frame (G : V → E → V → Prop) (M : E → Mat X) (T : V → Mat X) : Prop where
  isometry : ∀ x, BasisChange (T x)
  edge : ∀ x i y, G x i y → T y = M i * T x

theorem frames (c : Connected G r) (h : Consistent G r) (f : Controls M) :
    ∃ T, Frame G M T ∧ T r = 1 := by
  obtain ⟨L,w⟩ := chart c h
  refine ⟨fun x => productOf M (L x),⟨fun _ => sends f _,fun x i y e => ?_⟩,?_⟩
  · obtain ⟨u,p⟩ := c x
    rw [w (p.step e),w p,collapse f,collapse f,step]
  dsimp only
  rw [w .start,collapse f,nil]

theorem Frame.follows (t : Frame G M T) (a : Walk G x y u) :
    T y = productOf M u * T x := by
  induction a with
  | start => rw [nil,one_mul]
  | step _ g ih => rw [t.edge _ _ _ g,ih,step,mul_assoc]

theorem Frame.ratio (t : Frame G M T) (a : Walk G x y u) :
    T y * (T x)ᴴ = productOf M u := by
  rw [t.follows a,mul_assoc,inverse (t.isometry x),mul_one]

theorem Frame.compare (t : Frame G M T) {U : V → Mat X} (s : Frame G M U)
    (c : Connected G r) (x y : V) : T y * (T x)ᴴ = U y * (U x)ᴴ := by
  obtain ⟨a,h⟩ := c x
  obtain ⟨b,g⟩ := c y
  have e (R : V → Mat X) (j : Frame G M R) :
      R y * (R x)ᴴ = productOf M b * (productOf M a)ᴴ := by
    rw [j.follows g,j.follows h,Matrix.conjTranspose_mul,← mul_assoc,
      mul_assoc _ (R r),inverse (j.isometry r),mul_one]
  exact (e _ t).trans (e _ s).symm

end ClockNetwork.FreeClock
