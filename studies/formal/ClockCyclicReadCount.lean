import Formal.ClockCyclicReadTransfer

/-!
The calibrated reader for the uniform band continues to work after reweighting. Positive weights on the whole band keep the capacity exactly m.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CyclicRead
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}
open BandClock (Site band node atom localClock)
variable {P δ : ℝ} {x y : Site d} {w : Fin r → ℝ}
variable {u : Fin r → ℝ} {z : I → Site d → ℂ}
variable {R : Operator (Site d)} {B : I → Operator (Site d)}


def uniform (r : ℕ) (_ : Fin r) := 1/(r:ℝ)

theorem regular (p : 0 < r) : Law (uniform r) ∧ ∀ i, 0 < uniform r i := by
  have e (i : Fin r) : 0 < uniform r i := by unfold uniform;positivity
  refine ⟨⟨fun i => (e i).le,?_⟩,e⟩
  simp only [uniform,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem band_eq (d r : ℕ) : source d (uniform r) = band d r := by
  unfold source band
  exact sum_congr rfl fun k _ => by rw [uniform,div_div,one_div,BandClock.amount]

theorem calibrated (p : 0 < r) (q : 0 < m) (h : d = r*m) (g : Law w) :
    TickLimit.Calibrated (BandClock.total d)
      (TickLimit.list m (localClock d) (source d w) (π/m)) := by
  obtain ⟨T,a,b⟩ := BandMaximum.calibrated p q h
  rw [← band_eq] at a
  let z := fun i : Fin m => ExchangeRead.phase (localClock d) (2*i.val*(π/m))
  have f (i : Fin m) : UnitPhases (z i) := fun _ => ToneRead.unit _
  have l := (BandMaximum.threshold p q h).1
  exact ⟨T,transfer (p.trans_le l) l (regular p).1 (regular p).2 g f a,b⟩

theorem count (p : 0 < r) (q : 0 < m) (h : d = r*m) (g : Law w) (a : ∀ i, 0 < w i)
    (b : ∀ j, UnitPhases (z j))
    (e : TickLimit.Reads B (fun j => rotate (z j) (source d w))) :
    Fintype.card I ≤ m := by
  have l := (BandMaximum.threshold p q h).1
  have y := transfer (p.trans_le l) l g a (regular p).1 b e
  rw [band_eq] at y
  exact BandMaximum.count p q h z b y

end ClockNetwork.CyclicRead
