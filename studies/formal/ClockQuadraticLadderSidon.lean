import Formal.ClockQuadraticLadderPairs

/-!
Only matched levels are populated. On those levels, the new clock separates all pairs except exchanges.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.QuadraticLadder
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


theorem weak (u : 2*radius d < D) : Weak (left d D) := by
  intro i j k l _ _ h
  rcases pairs u h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact pair_comm _ _

theorem separated (u : 2*radius d < D) (r : ℕ) :
    Epoch.Separated (ExchangeRead.localFreq (left d D)) (band d r) := by
  apply Epoch.sufficient (P:=fun x => x.1 = x.2) _ (fun _ _ => BandClock.present)
  intro x y a b c e s
  change left d D y.1.1 + left d D y.2.1 = left d D x.1.1 + left d D x.2.1 at s
  rcases pairs u s with ⟨p,q⟩|⟨p,q⟩
  · left
    exact Prod.ext (Prod.ext p.symm (a.symm.trans (p.symm.trans c)))
      (Prod.ext q.symm (b.symm.trans (q.symm.trans e)))
  right
  exact Prod.ext (Prod.ext p (c.symm.trans (p.trans b)))
    (Prod.ext q (e.symm.trans (q.trans a)))

theorem ordered (u : 2*radius d < D) : StrictMono (left d D) :=
  GridRadius.ordered (fits d) u

theorem forbidden (u : 2*radius d < D) (p : 2 ≤ r) (q : r ≤ d) :
    ¬SumCapacity.Can (ExchangeRead.localFreq (left d D)) (band d r) 2 :=
  TwoRead.sufficient p q (ordered u).injective (weak u)

theorem short (u : 2*radius d < D) (p : 2 ≤ r) (q : r ≤ d) (a : s < t) :
    let F := ExchangeRead.localFreq (Y:=Fin d) (left d D)
    ¬PhaseDrift.Possible (Origins F s t) F (band d r) 2 :=
  fun x => forbidden u p q ((any_interval (BandClock.source (by omega) q) a).mp x)

end ClockNetwork.QuadraticLadder
