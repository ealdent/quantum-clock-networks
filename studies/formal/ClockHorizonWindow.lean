import Formal.ClockHorizonTradeoff

/-!
The largest symmetric window is the supremum over fixed binary readers conserving both total energies.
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


def Wins (d r D : ℕ) (τ : ℝ) :=
  0 ≤ τ ∧ ∃ (s : ℝ) (M : Operator (Site d × Site d)), Effect M ∧ Conserves M (H d D) ∧
    ∀ t, |t| ≤ τ → (1+bound d r)/2 < ExchangeRead.fair M (Freq d D) (band d r) t s

def limit (d r D : ℕ) := sSup {τ : ℝ | Wins d r D τ}

theorem witness (p : 0 < r) (q : 4*r ≤ d) (u : 2*radius d < D)
    (b : 0 ≤ τ) (g : angle d D τ ∈ Set.Icc 0 (π/2))
    (k : bound d r < margin d r D τ) : Wins d r D τ := by
  refine ⟨b,BandFilter.delay,report d r,proper p q,(separation p q u b g k).1,fun t e => ?_⟩
  have j := k.trans_le (start p q (by omega) g e)
  rw [QuadraticLadder.flag_score]
  unfold detect at j
  linarith only [j]

theorem below (p : 0 < r) (q : r ≤ d) (u : 2*radius d < D)
    (x : Wins d r D τ) : τ < π*D := by
  by_contra! e
  obtain ⟨_,s,M,a,_,w⟩ := x
  obtain ⟨t,⟨h,k⟩,b,_⟩ := QuadraticLadder.ceiling u p q s (-τ) a
  have l : |t| ≤ τ := by
    rw [abs_le]
    unfold EpochPeriod.length at k
    exact ⟨h,by linarith⟩
  exact b.not_gt (w t l)

theorem bracket (p : 0 < r) (q : r ≤ d) (u : 2*radius d < D)
    (x : Wins d r D τ) : τ ≤ limit d r D ∧ limit d r D ≤ π*D := by
  have b : ∀ x ∈ {v | Wins d r D v}, x ≤ π*D := fun _ e => (below p q u e).le
  exact ⟨le_csSup ⟨_,b⟩ x,csSup_le ⟨τ,x⟩ b⟩

end ClockNetwork.Horizon
