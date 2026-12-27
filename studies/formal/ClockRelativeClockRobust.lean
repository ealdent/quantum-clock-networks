import Formal.ClockRelativeClockNoise

/-!
A sharp minimax value at every wiring error budget. A fair coin is optimal once an adversary can hide one bank's parity completely.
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
local instance (priority := 2000) : DecidableEq (Fin 3) := fun i j => Classical.propDecidable (i=j)
local instance (priority := 2100) : DecidableEq (X × X) := fun i j => Classical.propDecidable (i=j)
variable {T : Operator (Ports X × Ports Y)} {p q : Order}
variable {I : Type} [Fintype I] {δ ε : ℝ}

def protect (δ : ℝ) (T : Operator (Ports X × Ports Y)) :=
  if δ ≤ 1/2 then T else OddMeter.average T (1-T)

theorem safe (δ : ℝ) (e : fits T) : fits (protect δ T) := by
  unfold protect
  split
  · exact e
  exact ⟨OddMeter.effect e.1 (Abstain.complement e.1),fun F J =>
    OddMeter.commutes (e.2 F J) (e.2 F J)⟩

theorem fair (T : Operator (Ports X × Ports Y))
    (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ) (p : Order) (t : ℝ) (w : BasisChange W)
    (B : Model V) (g : dot y y = 1) (l : Fin 3 → ℝ) (q : Order) (s : ℝ) (r : BasisChange R)
    (a b : Bool) :
    success (OddMeter.average T (1-T)) C x d p t W B y l q s R a b = 1/2 := by
  have j : State (trial C x d p a t W ⊗ₖ trial B y l q b s R) :=
    CycleProbe.product (state C h _ t w) (state B g _ s r)
  unfold success correct
  rw [OddMeter.affine T T j]
  split <;> ring

theorem guarantee (w : Wiring I) (z : w.error ≤ δ)
    (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ)
    (B : Model V) (g : dot y y = 1) (l : Fin 3 → ℝ) (t s : I → ℝ)
    {W : I → Mat (X × X)} {R : I → Mat (Y × Y)}
    (e : ∀ i, BasisChange (W i)) (f : ∀ i, BasisChange (R i)) (u v : Bool) :
    attenuate (bound δ) (value C x d B y l) ≤
      w.rate (protect δ (compare C x d B y l)) C x d t W B y l s R u v := by
  rw [protect,bound]
  split
  · rename_i b
    rw [min_eq_left b,attenuated w C h d B g l t s e f]
    exact monotone z C x d B y l
  rename_i b
  rw [min_eq_right (le_of_not_ge b),Wiring.rate]
  have m (i : I) := fair (compare C x d B y l) C h d (w.first i) (t i) (e i)
    B g l (w.second i) (s i) (f i) u v
  simp only [m,← sum_mul,w.total,attenuate]
  linarith

theorem robust (hδ : 0 ≤ δ)
    (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ)
    (B : Model V) (g : dot y y = 1) (b : ℝ) :
    (∃ T, fits T ∧ ∀ {J : Type} [Fintype J] (w : Wiring J), w.error ≤ δ →
      ∀ t s W R, (∀ i, BasisChange (W i)) → (∀ i, BasisChange (R i)) → ∀ u v,
        attenuate (bound δ) (value C x d B y (centered b)) ≤
          w.rate T C x d t W B y (centered b) s R u v) ∧
    ∀ T, Effect T → ∀ t s, ∃ w : Wiring Bool, w.error ≤ δ ∧
      ∃ W, Allowed (UnitaryClock.total C) W ∧ ∃ R, Allowed (UnitaryClock.total B) R ∧
        average (w.rate T C x d (fun _ => t) (fun _ => W)
          B y (centered b) (fun _ => s) (fun _ => R)) ≤
        attenuate (bound δ) (value C x d B y (centered b)) := by
  refine ⟨⟨_,safe δ (conserved C x d B y (centered b)),?_⟩,?_⟩
  · intro J _ w z t s W R e f u v
    exact guarantee w z C h d B g _ t s e f u v
  intro T m t s
  exact ⟨_,by rw [error];exact min_le_left _ _,worst hδ C h d B g b m (Equiv.refl _) t s⟩

end ClockNetwork.RelativeClock
