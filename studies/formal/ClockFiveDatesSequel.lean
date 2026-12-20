import Formal.ClockFiveDatesSector

/-!
On the neutral outcome of the first rotation, retain the projected vector and measure a different rotation. This produces a single effect without conditioning the reported score.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}

def sequel (U V : Mat X) :=
  sector U (conj omega) + sector U 1 * sector V omega * sector U 1

def neutral (U : Mat X) (x : X → ℂ) := sector U 1 *ᵥ x

theorem lawful {A : Mat X} (h : Commute A U) (k : Commute A V) :
    Commute A (sequel U V) :=
  (conserved h _).add_right (((conserved h _).mul_right (conserved k _)).mul_right (conserved h _))

theorem herm (h : Third U) (k : Third V) : (sequel U V).IsHermitian := by
  unfold Matrix.IsHermitian sequel
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    (hermitian h _).eq,(hermitian h _).eq,(hermitian k _).eq,mul_assoc]

theorem split (h : Third U) (V : Mat X) (x : X → ℂ) :
    mean (op (sequel U V)) x = mean (op (sector U (conj omega))) x +
      mean (op (sector V omega)) (neutral U x) := by
  have l : ∀ y, dot x (sector U 1 *ᵥ y) = dot (neutral U x) y :=
    fun y => BinarySign.symmetric (hermitian h 1) x y
  change (dot x (sequel U V *ᵥ x)).re = _
  rw [sequel,Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    dot_add_r,Complex.add_re,l]
  rfl

theorem mass (h : Third U) (x : X → ℂ) :
    weight (neutral U x) + mean (op (sector U omega)) x +
      mean (op (sector U (conj omega))) x = weight x := by
  have p := CycleProbe.projection (hermitian h 1) (projects h CycleProbe.plain)
  have r := congrArg (fun A => (dot x (A *ᵥ x)).re) (complete U)
  dsimp only at r
  rw [Matrix.add_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,dot_add_r,dot_add_r,
    Complex.add_re,Complex.add_re,dot_self,Complex.ofReal_re] at r
  change weight (op (sector U 1) x) + _ + _ = _
  rw [← p.probability]
  exact r

theorem valid (h : Third U) (k : Third V) : Effect (op (sequel U V)) := by
  have r := nonnegative h CycleProbe.other
  have p := nonnegative h CycleProbe.primitive
  have s := nonnegative k CycleProbe.primitive
  refine ⟨BinarySign.symmetric (herm h k),fun x => ?_,fun x => ?_⟩
  · rw [split h]
    exact add_nonneg (r.lower x) (s.lower _)
  rw [split h]
  linarith only [p.lower x,mass h x,s.upper (neutral U x)]

end ClockNetwork.FiveDates
