import Formal.ClockPortPolyInput
import Formal.ClockPortPolyProduct

/-!
Any detector that beats chance for every allowed frame and origin must have positive contrast when evaluated at two specific origins and the identity frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortPoly
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (clock qubit binary weights vector)
open ShellSign (Allowed)
open UnitaryClock (total localLaw)
open ToneRead (spin)
open scoped Matrix ComplexConjugate Real
open Polynomial
variable {m n : ℕ} {f g : ℝ → ℝ} {p q : ℝ} {J I : Type} [Fintype I]
variable {U V : ℝ → Bool → ℂ} {a b c z : ℂ}
variable {d : I → ℝ} {t : ℝ} {M : Operator (I → Lab)}
open CycleProbe (changeBasis)

def Wins (d : I → ℝ) (M : Operator (I → Lab)) (p : ℝ) :=
  ∀ a W, Allowed (total OddFlip.clock) W →
    1/2 < ShellSign.outcome OddFlip.clock (qubit p) d (-d) M a W

def level (d : I → ℝ) (M : Operator (I → Lab)) (p : ℝ) (s : Bool) :=
  RayFrame.read M (fun i => sample (d i) p s)

def bias (d : I → ℝ) (M : Operator (I → Lab)) (p : ℝ) :=
  level d M p true + level d M p false -
    (level (-d) M p true + level (-d) M p false)

theorem population (d : I → ℝ) (M : Operator (I → Lab)) :
    Degree (Fintype.card I) (bias d M) := by
  have g (a : I → ℝ) := readout M (fun i => sample (a i)) (fun i => affine (a i))
  exact (g d).sub (g (-d))

theorem edges (d : I → ℝ) (M : Operator (I → Lab)) (h : p=0 ∨ p=1) :
    bias d M p = 0 := by
  have w (s : Bool) : level d M p s = level (-d) M p s :=
    congrArg (RayFrame.read M) (funext fun _ => endpoint h _ _ s)
  rw [bias,w,w,sub_self]

local instance (priority := 2000) : DecidableEq Lab := fun a b => Classical.propDecidable (a=b)

def home : Mat Lab := UnitaryClock.phases (localLaw OddFlip.clock) 0

theorem legal : Allowed (total OddFlip.clock) home := ShellSign.phase_allowed _ _ _

omit [Fintype I] in
theorem baseline (p : ℝ) (s : Bool) (d : I → ℝ) :
    ShellSign.inputs OddFlip.clock (qubit p) d (origin s) home =
      fun i => sample (d i) p s := by
  funext i
  simp only [ShellSign.inputs,home,changeBasis,UnitaryClock.zero,
    Matrix.conjTranspose_one,one_mul,mul_one]
  rfl

theorem rates (p : ℝ) (s : Bool) (d : I → ℝ) (M : Operator (I → Lab)) :
    ShellSign.outcome OddFlip.clock (qubit p) d (-d) M (origin s) home =
      (level d M p s + 1 - level (-d) M p s)/2 := by
  rw [ShellSign.outcome,baseline,baseline]
  rfl

theorem live (w : Wins d M p) : 0 < bias d M p := by
  have g (s : Bool) := w (origin s) home legal
  simp only [rates] at g
  unfold bias
  linarith [g true,g false]

theorem swapped (w : Wins d M p) (h : p ∈ Set.Icc (0:ℝ) 1) : bias d M (1-p) < 0 := by
  have g (s : Bool) : ShellSign.outcome OddFlip.clock (qubit (1-p)) d (-d) M
      (origin s) home < 1/2 := by
    obtain ⟨R,r,e⟩ := OddFlip.opposite_scores (OddFlip.reflects h.1 h.2) 0 (origin s) d
    linarith only [e home M,w 0 _ (OddFlip.together legal r)]
  simp only [rates] at g
  unfold bias
  linarith [g true,g false]

end ClockNetwork.PortPoly
