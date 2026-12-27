import Formal.ClockTwoReadFull

/-!
A report anywhere requires a populated two-copy sector with at least twice the rank many ordered pairs. In particular a ladder shorter than this cannot be rescued by retuning its steps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwoRead
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open SumCapacity (Can)
attribute [-instance] Fintype.decidablePiFintype

variable {S T : Finset (Bool → Site d)} {X Y : Bool → Site d} {z : ℝ}


omit [Fintype Z] in
theorem instance_free (a b : Fintype Z) (S : Finset Z) :
    @Covers Z a ρ S ↔ @Covers Z b ρ S := by rw [Subsingleton.elim a b]

theorem test (p : 0 < r) (q : r ≤ d) (h : Function.Injective A) :
    Can (ExchangeRead.localFreq A) (band d r) 2 ↔
      ∃ z, ¬Covers (plain (band d r) Bool) (group A r z) := by
  have e := (TimeRead.exact (F:=ExchangeRead.localFreq A) (BandClock.source p q) Bool).trans
    (TimeRead.injective (distinct h))
  rw [Fintype.card_bool] at e
  refine e.trans (exists_congr (fun z => not_congr ?_))
  exact instance_free _ _ _

theorem needed (p : 0 < r) (q : r ≤ d) (h : Function.Injective A)
    (b : Can (ExchangeRead.localFreq A) (band d r) 2) :
    ∃ z, 2*r ≤ (group A r z).card := by
  obtain ⟨z,e⟩ := (test p q h).mp b
  exact ⟨z,le_of_not_gt fun t => e (full h q t)⟩

theorem lower (p : 0 < r) (q : r ≤ d) (h : Function.Injective A)
    (b : Can (ExchangeRead.localFreq A) (band d r) 2) : 2*r ≤ d := by
  obtain ⟨z,e⟩ := needed p q h b
  exact e.trans (size h r z)

end ClockNetwork.TwoRead
