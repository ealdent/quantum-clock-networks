import Formal.ClockCyclicReadCost

/-!
With the prescribed purity P, the cyclic detector gives the same success probability on both signs, all origins and all common phases.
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


def rate (P : ℝ) (m : ℕ) := (1+P*PhaseCircle.constant m)/2
def ceiling (P : ℝ) := 1/2+P/π

def Robust (F H : Z → ℝ) (ρ : Mat Z) (s x : ℝ) :=
  ∃ T, Effect T ∧ ExchangeRead.Legal H T ∧
    ∀ v, UnitPhases v → ∀ t f, ExchangeRead.win T F (rotate v ρ) t s f = x

theorem robust (p : 0 < r) (q : 0 < m) (h : d = r*m) (g : Law w) :
    Robust (localClock d) (BandClock.total d) (source d w) (π/m) (rate (squareMass w) m) := by
  have l := (BandMaximum.threshold p q h).1
  refine ⟨ExchangeRead.reader (BandClock.total d) (localClock d) (π/m),ExchangeRead.valid ..,ExchangeRead.laws ..,fun v b t f => ?_⟩
  rw [ExchangeRead.same_win (state (p.trans_le l) l g) (stationary d w) _ _ _ _ b,
    attains p q h g,rate]

open Filter Topology

theorem limit (P : ℝ) : Tendsto (rate P) atTop (𝓝 (ceiling P)) := by
  have k := (PhaseCircle.limit.const_mul P).const_add 1
  convert k.div_const 2 using 2
  unfold ceiling
  ring

theorem shortfall (h : 0 < P) (p : 0 < m) :
    rate P m < ceiling P ∧
    (π*P/12) ≤ (m:ℝ)^2 * (ceiling P - rate P m) := by
  have b : 0 < π*P/12 := by positivity
  have q := mul_le_mul_of_nonneg_left (PhaseCircle.scales p).1 h.le
  unfold PhaseCircle.scaled at q
  have t : (π*P/12) ≤ (m:ℝ)^2 * (ceiling P - rate P m) := by
    unfold rate ceiling
    convert mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 1/2) using 1 <;> ring
  exact ⟨sub_pos.mp (pos_of_mul_pos_right (b.trans_le t) (sq_nonneg _)),t⟩

end ClockNetwork.CyclicRead
