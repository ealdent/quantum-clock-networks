import Formal.ClockSumCapacityMesh

/-!
Apply the grid obstruction to the matched Fourier-band state, allowing any strictly ordered pair of complementary ladders and any common denominator.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SumCapacity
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

open FiniteLadder
attribute [-instance] Fintype.decidablePiFintype
variable {u : Fin d → Z} {D L : ℕ}


theorem bound (a : Ladder A B η) (i : Fin d) : A i ≤ ↑(d-1) := by
  rw [Nat.cast_sub (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)),Nat.cast_one]
  exact (le_add_of_nonneg_right (a.range i).2).trans_eq (a.paired i)

theorem cost (p : 0 < r) (q : r < d) (a : Ladder A B η)
    (b : 0 < D) (g : OnGrid A D)
    (z : ExactCost (ExchangeRead.localFreq A) (band d r) (r+1)) :
    d ^ r ≤ r ^ r * (r*(D*(d-1))+1) := by
  have m : ¬Can (ExchangeRead.localFreq A) (band d r) r :=
    fun y => (Nat.not_succ_le_self r) ((z.1 r).mp y)
  have u := lower (BandClock.source p q.le) (band_letters p a.first.injective) b g (bound a) m
  rwa [BandClock.rank p q] at u

theorem early (p : 0 < r) (q : r < d) (a : Ladder A B η)
    (b : 0 < D) (g : OnGrid A D) (l : r ^ n * (n*(D*(d-1))+1) < d ^ n) :
    Can (ExchangeRead.localFreq A) (band d r) n := by
  apply limited (BandClock.source p q.le) (band_letters p a.first.injective) b g (bound a)
  rwa [BandClock.rank p q]

end ClockNetwork.SumCapacity
