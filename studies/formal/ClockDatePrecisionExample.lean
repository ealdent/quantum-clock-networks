import Formal.ClockDatePrecisionAverage

/-!
Sixteen calibrated dates on the perturbed 48-level ladder. A single sharp conserving measurement has worst-label error below 0.838 parts per million and uniform-prior error below 0.317 parts per million.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DatePrecision
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open BandClock (band Site atom)
variable {d r m D : ℕ} {F L : Z → ℝ} {s : ℝ}
open Real
open ScheduleGap (leakage)
open QuadraticLadder (bow left Freq)
open ExchangeRead (shifted)
open PhaseAccuracy (twist)
variable {G : Z → ℝ} {t : ℝ} {u : Z → ℂ}
open BandClock (localClock)


theorem endpoints :
    individual 48 16 552000 < 837749/10^12 ∧
    expected 48 16 552000 < 316483/10^12 := by
  have w := pow_lt_pow_left₀ pi_lt_d6 pi_pos.le (by decide : (2:ℕ) ≠ 0)
  norm_num [individual,expected,variance,moment,div_pow,mul_pow]
  constructor <;> linarith only [w]

theorem reader (p : 0 < r) (q : 0 < m) (h : d = r*m) (D : ℕ) :
    ∃ V : Fin m → Operator (Site d), TickLimit.Reads V (ideal d r m) ∧
      DateReader.Legal (QuadraticLadder.H d D) V ∧ (∀ x, Storage.Sharp (V x)) ∧
      (∀ x, DateReader.mistake V (actual d r m D) x ≤ individual d m D) ∧
      averageError V (actual d r m D) ≤ expected d m D := by
  obtain ⟨V,hv,t⟩ := perfect p q h D
  exact ⟨V,hv,⟨hv.1,fun x => (t x).2⟩,fun x => (t x).1,risk p q h D hv⟩

theorem example48 :
    ∃ V : Fin 16 → Operator (Site 48), TickLimit.Reads V (ideal 48 3 16) ∧
      DateReader.Legal (QuadraticLadder.H 48 552000) V ∧ (∀ x, Storage.Sharp (V x)) ∧
      (∀ x, DateReader.mistake V (actual 48 3 16 552000) x < 837749/10^12) ∧
      averageError V (actual 48 3 16 552000) < 316483/10^12 := by
  obtain ⟨V,a,b,c,e,f⟩ := reader (by decide : 0 < 3) (by decide : 0 < 16)
    (by decide : 48 = 3*16) 552000
  exact ⟨V,a,b,c,fun x => (e x).trans_lt endpoints.1,f.trans_lt endpoints.2⟩

end ClockNetwork.DatePrecision
