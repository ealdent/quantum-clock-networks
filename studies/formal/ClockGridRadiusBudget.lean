import Formal.ClockCompactGridResult

/-!
For a complementary ladder, cost exactly r plus one is equivalent to failure at rank r. All larger budgets already work with an arbitrary shared phase profile.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridRadius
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

variable {L D : ℕ} {o z : Fin d} {w : Fin d → ℕ}

variable {X Y : I → Fin d}

open CompactGrid (Supports Least)
open FiniteLadder (OnGrid)
open SumCapacity (Can)
variable {v : Fin d → ℤ} {R : ℕ}


theorem monotone (u : Can F ρ m) (b : m ≤ n) : Can F ρ n := by
  obtain ⟨I,c,k,e⟩ := u
  exact ⟨I,c,k.trans b,e⟩

theorem threshold (p : 0 < r) (h : r < d) (a : Ladder A B η) :
    ExactCost (ExchangeRead.localFreq A) (band d r) (r+1) ↔
      ¬Can (ExchangeRead.localFreq A) (band d r) r := by
  constructor
  · intro y z
    exact (Nat.not_succ_le_self _) ((y.1 r).mp z)
  intro z
  let L := ExchangeRead.localFreq (Y:=Fin d) A
  have k := BandClock.source p h.le
  have t (n : ℕ) : Can L (band d r) n ↔ r+1 ≤ n := by
    refine ⟨fun b => Nat.succ_le_of_lt (lt_of_not_ge fun m => z (monotone b m)),?_⟩
    exact fun b => FiniteLadder.enough k (BandDetune.stationary a r) L
      ((BandClock.threshold a.first.injective p h n).mpr b)
  exact ⟨t,fun _ _ e n => (any_interval k e).trans (t n)⟩

def offset (v : Fin d → ℤ) (X : I → Fin d) : ℤ := ∑ k, v (X k)
def pos (X : I → Fin d) : ℕ := ∑ k, (X k).val

def code (D : ℕ) (v : Fin d → ℤ) (i : Fin d) : ℝ := i.val + (v i:ℝ)/D

theorem split (D : ℕ) (v : Fin d → ℤ) (X : I → Fin d) :
    PhaseDrift.frequency (code D v) X = pos X + (offset v X : ℝ)/D := by
  simp only [PhaseDrift.frequency,code,pos,offset,Nat.cast_sum,Int.cast_sum,sum_add_distrib,sum_div]

end ClockNetwork.GridRadius
