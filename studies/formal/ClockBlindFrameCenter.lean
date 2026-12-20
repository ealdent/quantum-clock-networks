import Formal.ClockBlindFrameWorst

/-!
An invariant linear functional preserves every strict contrast of the original reader. Only after averaging may the two orientations be recentered independently.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Actions Fixed mixes)
open CycleProbe (changeBasis)
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real
variable {I X : Type} [Fintype I] [Fintype X]
variable {U V W : Mat X} {L : X → ℝ} {A B : Mat (I → X)} {M : Operator (I → Lab)}
variable {p t a : ℝ} {d : I → ℝ}
local instance (priority := 2000) : DecidableEq (I → X) := fun x y => Classical.propDecidable (x=y)
variable {Y : Mat Lab} {R D : Mat (I → Lab)}

def plain (p : ℝ) (d : I → ℝ) : I → Mat Lab :=
  fun i => UnitaryClock.source clock (ray (qubit p)) (d i)

theorem stable (q : Fixed (group I) R) (w : Allowed (total clock) Y) (f : I → Mat Lab) :
    value R (fun i => changeBasis Y (f i)) = value R f := by
  rw [value,← action,value,pair,pair,
    UnitaryAverage.unchanged q (actions I) ⟨Y,w,rfl⟩]

theorem no_origin (q : Fixed (group I) R) (w : Allowed (total clock) Y)
    (p a : ℝ) (d : I → ℝ) :
    value R (ShellSign.inputs clock (qubit p) d a Y) = value R (plain p d) := by
  let V := UnitaryClock.phases (UnitaryClock.localLaw clock) a
  have h : Allowed (total clock) V := ShellSign.phase_allowed _ _ _
  have u : ShellSign.inputs clock (qubit p) d a Y =
      fun i => changeBasis (Y * V) (plain p d i) := by
    funext i
    rw [ShellSign.inputs,OddFlip.compose,plain]
    unfold V
    rw [OddFlip.move]
  rw [u,stable q (OddFlip.together w h)]

theorem better (m : R ∈ mixes (group I) (mat M)) (g : Wins d M p) :
    value R (plain p (-d)) < value R (plain p d) := by
  obtain ⟨Y,h,v⟩ := contrast m (plain p d) (plain p (-d))
  have c := g 0 Y h
  unfold ShellSign.outcome ShellSign.inputs at c
  simp only [zero_add] at c
  unfold plain at v ⊢
  linarith

theorem center (m : R ∈ mixes (group I) (mat M)) (q : Fixed (group I) R)
    (g : Wins d M p) (w : Allowed (total clock) Y) (a b : ℝ) :
    value R (ShellSign.inputs clock (qubit p) (-d) b Y) <
      value R (ShellSign.inputs clock (qubit p) d a Y) := by
  rw [no_origin q w,no_origin q w]
  exact better m g

theorem mirror (m : R ∈ mixes (group I) (mat M)) (q : Fixed (group I) R)
    (g : Wins d M p) (h : p ∈ Set.Icc (0:ℝ) 1) (w : Allowed (total clock) Y) (a b : ℝ) :
    value R (ShellSign.inputs clock (qubit (1-p)) d a Y) <
      value R (ShellSign.inputs clock (qubit (1-p)) (-d) b Y) := by
  obtain ⟨Q,x,u⟩ := OddFlip.swap (OddFlip.reflects h.1 h.2) 0 a (I:=I)
  obtain ⟨Z,z,v⟩ := OddFlip.swap (OddFlip.reflects h.1 h.2) 0 b (I:=I)
  have r := u Y (-d)
  rw [neg_neg] at r
  rw [← r,← v Y d,no_origin q (OddFlip.together w x),no_origin q (OddFlip.together w z)]
  exact better m g

end ClockNetwork.BlindFrame
