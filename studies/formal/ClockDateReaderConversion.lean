import Formal.ClockDateReaderBand

/-!
Quantitatively convert between a two-preparation contrast and single-input reading errors at twice the delay, for states uniform on their support.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateReader
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open BandClock (band Site atom)
variable {d r m D : ℕ} {F L : Z → ℝ} {s : ℝ}


def Legal (L : Z → ℝ) (M : I → Operator Z) :=
  Reservoir.POVM M ∧ ∀ i, Commute (Epoch.law L) (mat (M i))

theorem available (p : 0 ≤ c) (q : ∀ i, State (U i)) (v : ∀ i, Flat c (U i))
    (g : ∀ i, ExchangeRead.Stationary L (U i)) (o : I) :
    Legal L (calibrated c U o) ∧ errors (calibrated c U o) U ≤ c * TickLimit.cross U := by
  obtain ⟨a,b,t,_⟩ := achieves p q v o
  exact ⟨⟨a,b _ fun i => Epoch.diagonal_law (g i)⟩,t⟩

theorem conversion (p : 0 ≤ c) (a : State ρ) (v : Flat c ρ)
    (g : ExchangeRead.Stationary L ρ) (q : 2 ≤ m)
    (y : purity ρ ≤ (m:ℝ)*QuadraticLadder.diagonalMass ρ) (F : Z → ℝ) (s : ℝ) :
    let U := TickLimit.list m F ρ s
    let δ := CircleStability.loss m F ρ s
    (∀ M, Reservoir.POVM M → 2*c*δ ≤ (m:ℝ)*errors M U) ∧
    ∃ M, Legal L M ∧ errors M U ≤ 30*c*Real.pi*(m:ℝ)^5*δ := by
  let U := TickLimit.list m F ρ s
  have u := (TickLimit.schedule a F s m).state
  have x (i : Fin m) : Flat c (U i) := rotated (fun _ => ToneRead.unit _) v
  obtain ⟨b,t⟩ := CircleStability.both a q y F s
  constructor
  · intro M h
    have z := converse p u x h
    rw [Fintype.card_fin] at z
    linarith only [z,mul_le_mul_of_nonneg_left b p]
  obtain ⟨l,k⟩ := available p u x (fun _ => ExchangeRead.fixed_rotate g _) ⟨0,by omega⟩
  exact ⟨_,l,k.trans ((mul_le_mul_of_nonneg_left t p).trans_eq (by ring))⟩

end ClockNetwork.DateReader
