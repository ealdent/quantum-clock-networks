import Formal.ClockTwinFamilyLimit

/-!
One fixed conserved comparison, used after drawing one of the grid's ordered triples uniformly. The origins, frames and matched-parity shuffles may even vary with the draw.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinFamily
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open UnitaryClock (Model)
open ShellSign (Allowed)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {d : I → ℝ} {l : J → ℝ} {t s a b : ℝ}
open RelativeClock (Order parity mark Ports success)
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {n : ℕ} {δ : ℝ}
open TwinMinimum (Query rate)
open OddTrial (limits)
open GridLaw (Safe dates)
open RayFrame (Normal)
variable {A : Type} {f : A → X → ℂ} {s₀ : ℝ}
variable {W R : Mat (X × X)}

open TwinCompass (device)
abbrev Ticket (n : ℕ) := Fin (n+1)

def draw (F : Ticket n → ℝ) := (∑ i, F i) / (n+1:ℝ)

theorem average (F : Ticket n → ℝ) (r : ℝ) :
    draw (fun i => r + F i) = r + draw F := by
  have a : (n+1:ℝ) ≠ 0 := by positivity
  simp only [draw,sum_add_distrib,sum_const,card_univ,Ticket,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,add_div,mul_comm _ r,mul_div_cancel_right₀ _ a]

theorem physical (C : Model U) (e : dot x x = 1) (n : ℕ) (t : ℝ)
    (p q : Ticket n → Order) (j : ∀ i, parity (p i) = parity (q i))
    (a b : Ticket n → ℝ) {W R : Ticket n → Mat (X × X)}
    (w : ∀ i, BasisChange (W i)) (v : ∀ i, BasisChange (R i)) (u l : Bool) :
    draw (fun i => success (device X X) C x (triple n t i) (p i) (a i) (W i)
      C x (triple n t i) (q i) (b i) (R i) u l) = 1/2 + gain C x n t := by
  simp only [TwinCompass.twins C e _ _ _ (j _) _ _ (w _) (v _)]
  exact average (fun i : Ticket n => 2*(mark C x (triple n t i))^2/3) (1/2)

theorem one (C : Model U) (e : dot x x = 1) (d : Fin 3 → ℝ)
    (a b : ℝ) (w : BasisChange W) (v : BasisChange R) :
    rate (fun _ : Unit => TwinMinimum.branch d d (device X X) 1) C x C x a b W R =
      1/2 + 2*(mark C x d)^2/3 := by
  let P := Equiv.refl (Fin 3)
  have z := TwinCompass.twins C e d P P rfl a b w v
  have j : RelativeClock.average (success (device X X) C x d P a W C x d P b R)
      = 1/2 + 2*(mark C x d)^2/3 := by
    rw [RelativeClock.average,z,z,z,z]
    ring
  rw [TwinMinimum.single]
  simpa only [RelativeClock.average,RelativeClock.success,RelativeClock.correct,
    RelativeClock.trial,RelativeClock.schedule,Bool.false_eq_true,Bool.true_eq_false,
    ↓reduceIte,ParityRead.score] using j

end ClockNetwork.TwinFamily
