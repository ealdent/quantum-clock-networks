import Formal.ClockTimeReadBudget

/-!
Use the slot energy itself as a multiplier for the budget test. This removes all optimization over delays and all trigonometric functions from the decision.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TimeRead
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G W : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}
variable {D E : Z → ℂ} {x y : Z} {z : ℝ}
variable {L : Form Z}
variable {k l : I} {X Y : I → Z} {U : Bool → Operator (I → Z)}
variable {K : (Z → ℂ) → Prop} {A : Finset (I → Z)}

attribute [-instance] Fintype.decidablePiFintype

variable {e : I ↪ J} {Y₀ : J → Z}


def energyAt (F : Z → ℝ) (k : I) (x : I → Z) : ℂ := F (x k)

omit [Fintype Z] in
theorem flat (q : ExchangeRead.Short F s) :
    SliceRead.Flat (ratio F (one k s)) A ↔ SliceRead.Flat (energyAt F k) A := by
  constructor
  · intro b x m y n
    have e := b x m y n
    rw [singled,singled] at e
    exact congrArg Complex.ofReal (by_contra fun p => separates q p true e)
  intro b x m y n
  rw [singled,singled]
  exact congrArg _ (Complex.ofReal_injective (b x m y n))

theorem generator (h : State ρ) (q : ExchangeRead.Short F s) :
    Works F ρ (one k s) ↔
      SliceRead.Conflict (PhaseDrift.frequency F) (plain ρ I) (energyAt F k) := by
  rw [criterion h]
  simp only [SliceRead.Conflict,flat q]

theorem ranks (h : State ρ) (k : I) :
    PhaseDrift.Possible (BandDetune.Unknown F) F ρ (Fintype.card I) ↔
      SliceRead.Jump (PhaseDrift.frequency F) (plain ρ I) (energyAt F k) := by
  have q := ExchangeRead.short F
  rw [budget h q k,generator h q,SliceRead.jump]

theorem rows_test (h : State ρ) (p : Distinct F ρ) (I : Type) [Fintype I] :
    PhaseDrift.Possible (BandDetune.Unknown F) F ρ (Fintype.card I) ↔
      ∃ z, (rows (plain ρ I) (group F ρ I z)).rank < (group F ρ I z).card := by
  rw [TimeRead.exact h I,injective p]
  apply exists_congr
  intro z
  rw [CircuitRead.full]
  have l := (rows (plain ρ I) (group F ρ I z)).rank_le_card_height
  rw [Fintype.card_coe] at l
  omega

end ClockNetwork.TimeRead
