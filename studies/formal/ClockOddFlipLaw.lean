import Formal.ClockOddFlipGram

/-!
Center each occupied spectral measure. Opposite centered measures produce the same overlaps under time reversal up to a linear phase, regardless of degeneracy or empty levels.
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

def levels (C : Model U) (x : X → ℂ) := OddLag.center (OddLag.weight C x) C.F
def law (C : Model U) (x : X → ℂ) := OddLag.mass (OddLag.weight C x) (levels C x)
def Opposite (C : Model U) (x y : X → ℂ) := ∀ a, law C x a = law C y (-a)

variable {M : Type} [AddCommGroup M] [Module ℝ M]

theorem integral (h : OddLag.mass p F = OddLag.mass q G) (r : ℝ → M) :
    ∑ i, p i • r (F i) = ∑ i, q i • r (G i) := by
  let s := univ.image F ∪ univ.image G
  have b (i : X) (_ : i ∈ univ) : F i ∈ s := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have c (i : X) (_ : i ∈ univ) : G i ∈ s := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  rw [OddLag.collect p F r b,OddLag.collect q G r c,h]

theorem opposite (C : Model U) (x y : X → ℂ) :
    Opposite C x y ↔ OddLag.mass (OddLag.weight C x) (levels C x) =
      OddLag.mass (OddLag.weight C y) (-(levels C y)) := by
  simp only [Opposite,law,funext_iff,OddLag.mass,Pi.neg_apply,neg_eq_iff_eq_neg]

theorem wave (h : Opposite C x y) (t : ℝ) :
    OddLag.wave (OddLag.weight C x) (levels C x) t =
      OddLag.wave (OddLag.weight C y) (levels C y) (-t) := by
  have g := integral ((opposite C x y).mp h) (fun z => spin (z*t))
  simpa only [Complex.real_smul,OddLag.wave,Pi.neg_apply,neg_mul,mul_neg] using g

def offset (C : Model U) (x y : X → ℂ) :=
  OddLag.mean (OddLag.weight C x) C.F + OddLag.mean (OddLag.weight C y) C.F

theorem reflect (h : Opposite C x y) (t : ℝ) :
    OddLag.wave (OddLag.weight C x) C.F t =
      spin (offset C x y * t) * OddLag.wave (OddLag.weight C y) C.F (-t) := by
  have w := wave h t
  unfold levels at w
  rw [OddLag.centered_wave _ C.F t,OddLag.centered_wave _ C.F (-t),w,
    OddLag.phase,OddLag.phase,← mul_assoc,← ToneRead.add,offset,add_mul,mul_neg,add_neg_cancel_right]

end ClockNetwork.OddFlip
