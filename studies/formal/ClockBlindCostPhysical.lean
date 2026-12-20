import Formal.ClockBlindCostMatch

/-!
Close the reduction for arbitrary joint detectors. A single unsigned polynomial works simultaneously for all populations and all steps on which the reader wins.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindCost
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BlindFrame (oddPart plane localEntry rotated charge mid antisym)
open PortPoly (Lab Wins amplitude)
open LagMoment (Terms)
open PortRead (gain)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {i j k l n m a b : ℕ} {p q t u : ℝ}
variable {f g : ℝ → ℝ → ℝ} {F G : ℝ → ℝ → ℂ} {c z : ℂ} {x y : Lab}
variable {s w : Fin 3}
variable {d : I → Fin 3} {U V : I → Lab} {B : Finset I}
variable {R : Mat (I → Lab)} {M : Operator (I → Lab)}

theorem finset {J : Type} (B : Finset J) (f : J → ℝ → ℝ → ℂ) (h : ∀ j, Form n (f j)) :
    Form n (fun p t => ∑ j ∈ B, f j p t) := by
  induction B using Finset.induction_on with
  | empty => simpa using constant 0 n
  | @insert i B e ih =>
    simp only [sum_insert e]
    exact (h i).add ih

def trace (R : Mat (I → Lab)) (d : I → Fin 3) (p t : ℝ) :=
  (R * RayFrame.joint (BlindFrame.data d p t)).trace

theorem matrix (d : I → Fin 3) (h : ∀ x y, R x y ≠ 0 → BlindFrame.count x = BlindFrame.count y) :
    Form (Fintype.card I) (trace R d) := by
  unfold trace
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply finset
  intro x
  apply finset
  intro y
  by_cases w : R x y = 0
  · simp only [w,zero_mul]
    exact constant 0 _
  have v := matched (B:=univ) (U:=y) (V:=x) d (h x y w).symm
  rw [card_univ] at v
  exact v.smul (R x y)

theorem measured (d : I → Fin 3) (h : ∀ x y, R x y ≠ 0 → BlindFrame.count x = BlindFrame.count y) :
    Reduced (Fintype.card I) (BlindFrame.signal R d) :=
  reduce (matrix d h)

theorem physical (M : Operator (I → Lab)) (d : I → Fin 3) :
    ∃ f, Terms (Fintype.card I-3) f ∧
      ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) π, Wins (BlindStep.date d t) M p →
        0 < PortPoly.skew p * f p (PortRead.gain t) := by
  obtain ⟨R,h,g⟩ := BlindFrame.physical M d
  obtain ⟨f,k,r⟩ := measured d h
  refine ⟨f,k,fun p u t a w => ?_⟩
  have j := g p u t w
  rw [r p u t] at j
  exact pos_of_mul_pos_right j (scale_pos a).le

end ClockNetwork.BlindCost
