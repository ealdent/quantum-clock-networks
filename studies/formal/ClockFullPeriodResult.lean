import Formal.ClockFullPeriodRate

/-!
An exact family forcing d+1 distinct date classes for arbitrary finite schedules. A missing class defeats even unrestricted effects, while a complete period has a conserved test.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FullPeriod
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {f g : ℕ → X → ℂ} {U : Mat X} {v : X → ℂ}
variable {d n i j l m : ℕ} {z : ℂ}
variable {k : Fin (d+1)}

local instance (priority := 2000) : DecidableEq (Fin d) := fun a b => Classical.propDecidable (a=b)

theorem repeats (k : Fin (d+1)) (z : ℂ) :
    Period (orbit k z) d ∧ Period (reverse k z) d := by
  constructor
  · intro i
    unfold orbit SignWindow.run
    rw [cycle k i]
  intro i
  unfold reverse SignWindow.run
  rw [← Matrix.conjTranspose_pow,← Matrix.conjTranspose_pow,cycle k i]

def Requires (U : Mat X) (v : X → ℂ) (d : ℕ) :=
  let f := SignWindow.run U v
  let g := SignWindow.run U.conjTranspose v
  (∀ (Y : Type) [Fintype Y] (a : Y → ℕ),
    Beats (f ∘ a) (g ∘ a) ↔ Function.Surjective (residue d ∘ a)) ∧
  (∀ (Y : Type) [Fintype Y] (a : Y → ℕ), ¬Function.Surjective (residue d ∘ a) →
    ∀ M : Operator (Y → X), ∃ A, BasisChange A ∧ RayFrame.chance M (f ∘ a) (g ∘ a) A ≤ 1/2) ∧
  (∃ M, Fits M ∧ ∀ A, BasisChange A → 1/2+(1/2:ℝ)^(d+2) ≤
    RayFrame.chance M (sectionOf f (d+1)) (sectionOf g (d+1)) A)

theorem full (h : Minimum k z) (p : 2 ≤ d) (a : Complex.normSq z = 1)
    (s : z^(d+1) = Complex.I) : dot (start k z) (start k z) = 1 ∧
      Requires (step k) (start k z) d := by
  have nz : z ≠ 0 := by intro e; simp [e] at a
  have w := positive h nz p
  have u := source h w
  have v := back h w
  obtain ⟨r,t⟩ := repeats k z
  have m := silent h w p a
  obtain ⟨M,c,e⟩ := readout h w p s
  have y : Window (orbit k z) (reverse k z) (d+1) := by
    refine ⟨M,c,fun U b => ?_⟩
    rw [e U b]
    exact lt_add_of_pos_right _ (half_pos (strength w))
  refine ⟨ready h w,fun _ _ => schedule u v r t m y,?_,⟨M,c,?_⟩⟩
  · exact fun _ _ j l => RayFrame.blocked (missing u v r t m j l)
  intro U b
  exact le_trans (add_le_add_left (rate w p a) _) (e U b).symm.le

theorem every_position (d : ℕ) (p : 2 ≤ d) :
    ∃ (U : Mat (Fin d)) (v : Fin d → ℂ),
      BasisChange U ∧ dot v v = 1 ∧ Requires U v d := by
  obtain ⟨k,h⟩ := choose d (LateSign.turn d)
  exact ⟨step k,_,valid k,full h p (LateSign.turn_unit d) (LateSign.quadrature d)⟩

end ClockNetwork.FullPeriod
