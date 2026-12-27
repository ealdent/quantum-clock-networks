import Formal.ClockTwinFamilyLottery

/-!
Exact criterion for one unknown preparation copied independently across both banks. The same six-port randomized comparator covers the whole family, with arbitrary small spacings.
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

theorem classification [Nonempty A] (C : Model U) (e : Normal f) (m : ℕ) :
    Possible C f m ↔ 6 ≤ m ∧ Clear C f := by
  refine ⟨fun g => ⟨cost e g,necessary e g⟩,fun ⟨b,v⟩ => ?_⟩
  obtain ⟨t,h,_⟩ := GridLaw.window (Fintype.card X+2) one_pos
  exact build e ((margin C e (n:=Fintype.card X) (by omega) h).mpr v) b

theorem fixed [Nonempty A] (C : Model U) (e : Normal f) (r : Fintype.card X ≤ n+2)
    (h : Safe t (n+2)) :
    (∃ m, Possible C f m) ↔ Margin C f n t := by
  rw [margin C e r h]
  exact ⟨fun ⟨_,g⟩ => necessary e g,fun z => ⟨6,(classification C e 6).mpr ⟨le_rfl,z⟩⟩⟩

theorem uniform (C : Model U) (e : Normal f) (r : Fintype.card X ≤ n+2)
    (h : Safe t (n+2)) (z : Clear C f) :
    RelativeClock.fits (TwinCompass.device X X) ∧
    ∃ ε > (0:ℝ), ∀ i, ∀ p q : Ticket n → Order, (∀ j, parity (p j) = parity (q j)) →
      ∀ a b : Ticket n → ℝ, ∀ W R : Ticket n → Mat (X × X),
      (∀ j, BasisChange (W j)) → (∀ j, BasisChange (R j)) → ∀ u l,
      1/2 + ε ≤ draw (fun j => success (TwinCompass.device X X)
        C (f i) (triple n t j) (p j) (a j) (W j)
        C (f i) (triple n t j) (q j) (b j) (R j) u l) := by
  obtain ⟨ε,p,w⟩ := (margin C e r h).mpr z
  refine ⟨TwinCompass.fits _ _,ε,p,fun i p q j a b W R w₁ w₂ u l => ?_⟩
  rw [physical C (e i) n t p q j a b w₁ w₂ u l]
  exact add_le_add_left (w i) _

theorem separation [Nonempty A] (C : Model U) (e : Normal f) :
    Possible C f 6 ∧ ¬ OddPath.Contrast C f ↔
      Clear C f ∧ ∃ x ∈ limits f, ∃ y ∈ limits f, OddFlip.Opposite C x y := by
  rw [classification C e,OddPath.criterion C e,OddTrial.Robust,OddTrial.NoFlip]
  simp only [le_refl,true_and,not_forall,not_not,Subtype.exists,exists_prop]

end ClockNetwork.TwinFamily
