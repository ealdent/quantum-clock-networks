import Formal.ClockFlatClockCircuit

/-!
For any basis sector and nonconstant local spectrum,
these stationary states attain the upper bound rank + 1
on the minimum preparation count. Additional unused
basis labels cannot shorten the test.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FlatClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

theorem vanishes (p : i ∉ S) (u : Z → ℂ) : op (state S) u i = 0 := by
  simp [BinarySign.apply,row_zero p]

theorem contains (b : 2 ≤ S.card) (h : Fails F (state S) R) : S ⊆ R := by
  intro i p
  by_contra q
  apply h
  intro g u
  obtain ⟨v,a⟩ := deletion b p (fun j => g (F j) * op (state S) u j)
  refine ⟨v,fun j e => ?_⟩
  by_cases r : j ∈ S
  · exact a j (mem_erase.mpr ⟨fun z => q (z ▸ e),r⟩)
  simp only [vanishes r,mul_zero]

theorem minimal (p : i ∈ S) (q : j ∈ S) (e : F i ≠ F j) :
    Minimal F (state S) S :=
  colored (only_relation (one_lt_card.mpr ⟨i,p,j,q,fun a => e (congrArg F a)⟩)) p q e

theorem threshold (p : i ∈ S) (q : j ∈ S) (e : F i ≠ F j) (n : ℕ) :
    Enough F (state S) n ↔ S.card ≤ n := by
  have h := (minimal p q e).fails
  constructor
  · rintro ⟨R,u,m⟩
    exact (card_le_card (contains (two h) m)).trans u
  exact fun b => ⟨S,b,h⟩

theorem sharp (a : ∀ i ∈ S, ∀ j ∈ S, H i = H j)
    (p : i ∈ S) (q : j ∈ S) (e : F i ≠ F j) :
    State (state S) ∧ ExchangeRead.Stationary H (state S) ∧
    (state S).rank + 1 = S.card ∧
    ∀ n, Achievable H F (state S) n ↔ S.card ≤ n := by
  have b := two (minimal p q e).fails
  exact ⟨source b,fixed a,rank b,fun n =>
    (classification (source b) (fixed a)).trans (threshold p q e n)⟩

end ClockNetwork.FlatClock
