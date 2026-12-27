import Formal.ClockParityReadResult
import Formal.ClockBlindFrameGroup

/-!
Every common shuffle of three paired ports changes the imaginary cycle traces by the same sign. The permutation need never be learned.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RelativeClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange Actions)
open UnitaryClock (Model)
open ShellSign (Allowed)
open ParityRead (agree)
open OddScore (edge)
open BlindFrame (repeatOn)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {W : Mat (X × X)} {R : Mat (Y × Y)}
variable {d l : Fin 3 → ℝ} {t s a b : ℝ}

abbrev Order := Equiv.Perm (Fin 3)

def even (p : Order) := p 1 = p 0 + 1

def parity (p : Order) : ℝ := if even p then 1 else -1

def sign (a : Bool) : ℝ := if a then 1 else -1

def schedule (d : Fin 3 → ℝ) (p : Order) (a : Bool) : Fin 3 → ℝ :=
  if a then d ∘ p else -(d ∘ p)

theorem square (p : Order) : parity p * parity p = 1 := by
  unfold parity
  split <;> norm_num

theorem shuffle (f : Fin 3 → X → ℂ) (p : Order) :
    (edge (f ∘ p)).im = parity p * (edge f).im := by
  have r : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ((a=0 ∧ b=1 ∧ c=2) ∨ (a=1 ∧ b=2 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=1)) ∨
      ((a=2 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=0 ∧ c=2)) := by decide
  specialize r (p 0) (p 1) (p 2) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide))
  have u (g : Fin 3 → X → ℂ) :
      edge g = dot (g 2) (g 0) * dot (g 0) (g 1) * dot (g 1) (g 2) := by
    rw [OddScore.edge,RayFrame.loopValue,Fin.prod_univ_three,show OddPower.turn 0=2 by decide,
      show OddPower.turn 1=0 by decide,show OddPower.turn 2=1 by decide]
  rcases r with (⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩)|(⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩)
  all_goals
    simp only [parity,even,x,y]
  all_goals first
    | rw [if_pos (by decide),one_mul]
      apply congrArg Complex.im
      simp only [u,Function.comp_apply,x,y,z] <;> ring
    | rw [if_neg (by decide),neg_one_mul,← Complex.conj_im]
      apply congrArg Complex.im
      simp only [u,Function.comp_apply,x,y,z,map_mul,Resonance.dual]
      ring

def mark (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) :=
  (edge (ShellSign.list C x d)).im

theorem relabel (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (p : Order) (a : Bool) :
    mark C x (schedule d p a) = sign a * (parity p * mark C x d) := by
  have w : mark C x (d ∘ p) = parity p * mark C x d := shuffle (ShellSign.list C x d) p
  cases a
  · have u : edge (ShellSign.list C x (-(d ∘ p))) = conj (edge (ShellSign.list C x (d ∘ p))) :=
      RayFrame.reflected (OddScore.mirror C x (d ∘ p)) _
    rw [← w]
    simp only [schedule,sign,Bool.false_eq_true,↓reduceIte,neg_one_mul,mark,u,Complex.conj_im]
  simp only [schedule,sign,↓reduceIte,one_mul,w]

end ClockNetwork.RelativeClock
