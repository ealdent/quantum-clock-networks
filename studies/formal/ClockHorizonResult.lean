import Formal.ClockHorizonMaximum

/-!
At fixed rank the useful half-window grows as the reciprocal of the largest level shift. The lower bound is achieved by a single calibrated conserved readout.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Horizon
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

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

open Real
open GridRadius (code)
open FiniteLadder (OnGrid)
variable {τ ε : ℝ}

open QuadraticLadder (radius bow Freq H size bound flag)
open PhaseAccuracy (Safe budget)
variable {θ : ℝ}


theorem inverse (p : 0 < r) (q : 4*r ≤ d) (u : 2*radius d*r < D)
    (x : Wins d r D (scale d r D)) :
    1/(2*(r:ℝ)) ≤ size d D*limit d r D ∧ size d D*limit d r D ≤ π*radius d := by
  have a := bracket p (by omega) (narrow p u) x
  have b : 0 < D := by omega
  have w := positive (by omega : 3 ≤ d)
  have m : 0 < size d D := by unfold QuadraticLadder.size; positivity
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left a.1 m.le)
    apply le_of_eq
    rw [QuadraticLadder.size,scale]
    field_simp
  apply le_trans (mul_le_mul_of_nonneg_left a.2 m.le)
  apply le_of_eq
  rw [QuadraticLadder.size]
  field_simp

theorem family (p : 4 ≤ r) (u : 2*radius (BandRead.lengthFor r)*r < D) :
    let d := BandRead.lengthFor r
    let τ := scale d r D
    let ε := size d D
    (1/(2*(r:ℝ)) ≤ ε*limit d r D ∧ ε*limit d r D ≤ π*radius d) ∧
      Wins d r D τ ∧ Conserves (report d r) (H d D) ∧
      ¬Commute (Epoch.law (Epoch.gather (Freq d D))) (mat (report d r)) := by
  have b : 0 < r := by omega
  have q := BandRead.large b
  have g := (controlled b q u).1
  have a := (above p (BandRead.lengthFor r)).trans (lower b u)
  have w := zero_le_one.trans (enough b q u)
  have k := witness b q (narrow b u) w g a
  exact ⟨inverse b q u k,k,separation b q (narrow b u) w g a⟩

theorem detuned (p : 4 ≤ r) (a : 0 < η) (t : ℝ) :
    let d := BandRead.lengthFor r
    ∃ D, 2*radius d*r < D ∧ size d D < η ∧ t < scale d r D ∧ Wins d r D (scale d r D) := by
  let d := BandRead.lengthFor r
  have b : 0 < r := by omega
  have g := positive (show 3 ≤ d from by have := BandRead.large b;unfold d;omega)
  obtain ⟨D,l,v⟩ := exists_nat_gt (max (↑(2*radius d*r:ℕ) : ℝ)
    (max ((radius d:ℝ)/η) (t*(2*radius d*r)))) |>.imp fun _ h => max_lt_iff.mp h
  have u : 2*radius d*r < D := by exact_mod_cast l
  have w : 0 < D := by omega
  have e := max_lt_iff.mp v
  refine ⟨D,u,?_,?_,(family p u).2.1⟩
  · apply (div_lt_iff₀ (by positivity : (0:ℝ)<D)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ a).mp e.1
  exact (lt_div_iff₀ (by positivity : (0:ℝ) < 2*radius d*r)).mpr e.2

end ClockNetwork.Horizon
