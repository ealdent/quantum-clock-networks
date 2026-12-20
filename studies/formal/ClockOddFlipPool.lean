import Formal.ClockOddFlipCommon

/-!
When the source is drawn once per trial and hidden, a symmetric draw destroys the minimax direction advantage on every finite list. A biased draw multiplies the optimal margin by the prior imbalance.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddFlip
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed)
open UnitaryClock (Model embed drive)
open ToneRead (spin)
open scoped ComplexConjugate Matrix
open Filter Topology
variable {X I : Type} [Fintype X] [Fintype I] {J : Type}
variable {f g : J → X → ℂ} {c : J → ℂ}
variable {U V : Mat X} {C : Model U} {x y : X → ℂ} {s t b : ℝ}
variable {p q F G : X → ℝ} {d : I → ℝ}
variable {W R : Mat (X × X)} {M₀ : Operator (I → X × X)}
variable {a u v : ℝ}

def mixture (C : Model U) (x y : X → ℂ) (p : ℝ) (d : I → ℝ) (M : Operator (I → X × X))
    (a b : ℝ) (W : Mat (X × X)) :=
  p * ShellSign.outcome C x d (-d) M a W + (1-p) * ShellSign.outcome C y d (-d) M b W

def attenuate (p v : ℝ) := 1/2+(2*p-1)*(v-1/2)

theorem opposite_scores (h : Opposite C x y) (a b : ℝ) (d : I → ℝ) :
    ∃ R, Allowed (UnitaryClock.total C) R ∧ ∀ W M,
      ShellSign.outcome C x d (-d) M a (W*R) + ShellSign.outcome C y d (-d) M b W = 1 := by
  obtain ⟨R,r,z⟩ := swap (I:=I) h a b
  refine ⟨R,r,fun W M => ?_⟩
  rw [ShellSign.outcome,ShellSign.outcome,z,z,neg_neg]
  ring

theorem block (h : Opposite C x y) (d : I → ℝ) (M : Operator (I → X × X)) (a b : ℝ) :
    ∃ W, Allowed (UnitaryClock.total C) W ∧ mixture C x y (1/2) d M a b W ≤ 1/2 := by
  obtain ⟨R,r,z⟩ := opposite_scores h a b d
  obtain ⟨W,w,j⟩ := minimum C x d M a
  refine ⟨W,w,?_⟩
  rw [mixture]
  linarith [z W M,j _ (together w r)]

theorem upper (h : Opposite C x y) (p : 1/2 ≤ u) (q : u ≤ 1)
    (j : ∃ W, Allowed (UnitaryClock.total C) W ∧ ShellSign.outcome C x d (-d) M₀ a W ≤ v)
    (b : ℝ) :
    ∃ W, Allowed (UnitaryClock.total C) W ∧ mixture C x y u d M₀ a b W ≤ attenuate u v := by
  obtain ⟨R,r,z⟩ := opposite_scores h a b d
  obtain ⟨W,w,k⟩ := minimum C x d M₀ a
  obtain ⟨L,l,i⟩ := j
  have e : ShellSign.outcome C y d (-d) M₀ b W ≤ 1 - ShellSign.outcome C x d (-d) M₀ a W := by
    linarith [z W M₀,k _ (together w r)]
  refine ⟨W,w,?_⟩
  rw [mixture,attenuate]
  linarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr q),
    mul_le_mul_of_nonneg_left ((k L l).trans i) (show 0 ≤ 2*u-1 by linarith)]

theorem attain (h : Opposite C x y) (j : ∀ t W, BasisChange W →
    ShellSign.outcome C x d (-d) M₀ t W = v) (u a b : ℝ) (w : BasisChange W) :
    mixture C x y u d M₀ a b W = attenuate u v := by
  obtain ⟨R,r,z⟩ := opposite_scores h a b d
  have e := z W M₀
  rw [j _ _ (UnitaryAverage.compose w r.1)] at e
  rw [mixture,j _ _ w,show ShellSign.outcome C y d (-d) M₀ b W = 1-v by linarith,attenuate]
  ring

end ClockNetwork.OddFlip
