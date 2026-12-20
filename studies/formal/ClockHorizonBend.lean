import Formal.ClockHorizonCenter

/-!
For the positive quadratic shift, remove half its maximum before applying the finite-duration probability estimate.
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


def angle (d D : ℕ) (τ : ℝ) := size d D/2 * budget τ

theorem displacement (p : 0 < D) (x : Site d) :
    Freq d D x-localClock d x ∈ Set.Icc 0 (size d D) := by
  change ↑x.1.val+(bow x.1:ℝ)/D - x.1.val ∈ Set.Icc 0 (size d D)
  rw [add_sub_cancel_left]
  obtain ⟨m,u⟩ := QuadraticLadder.between x.1
  exact ⟨div_nonneg (by exact_mod_cast m) (by positivity),
    div_le_div_of_nonneg_right (by exact_mod_cast u) (by positivity)⟩

theorem safe (p : 0 < r) (q : 4*r ≤ d) (h : 0 < D)
    (g : angle d D τ ∈ Set.Icc 0 (π/2)) :
    Safe (BandFilter.reader d r) (Freq d D) (band d r) τ BandFilter.delay
      (BandRead.rate d r) (angle d D τ) := by
  have u (i : Site d) : Freq d D i - localClock d i ∈
      Set.Icc (size d D/2-size d D/2) (size d D/2+size d D/2) := by
    rw [sub_self,add_halves]
    exact displacement h i
  have b : angle d D τ = size d D/2*(2*τ+|BandFilter.delay|) := by
    rw [BandFilter.delay,abs_of_pos (by positivity)];rfl
  rw [b]
  exact lifted (BandClock.source p (by omega)) (BandRead.time_only p q) u (b ▸ g)

theorem early (p : 0 < r) (q : 4*r ≤ d) (h : 0 < D)
    (g : angle d D τ ∈ Set.Icc 0 (π/2)) (w : |t| ≤ τ) (f : Bool) :
    let δ := angle d D τ
    let Q := Abstain.answer (BandFilter.reader d r) (Freq d D) (band d r) t BandFilter.delay
    PhaseAccuracy.floorRate δ (BandRead.rate d r) ≤ Q f f ∧
    BandRead.rate d r - δ ≤ Q f f ∧ Q (!f) f ≤ sin δ ^ 2 ∧ Q (!f) f ≤ δ^2 := by
  have a := safe p q h g
  have b := PhaseAccuracy.intervals a w f
  have c := PhaseAccuracy.risk a w f
  exact ⟨b.1.1,c.1,b.2,c.2⟩

end ClockNetwork.Horizon
