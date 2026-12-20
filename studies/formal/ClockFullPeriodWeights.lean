import Formal.ClockNearSignTriangles
import Formal.ClockBandClockModes

/-!
A periodic unitary clock with only adjacent overlaps on a cycle. Subtract the smallest Fourier weight so that one of the d+1 modes can be removed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FullPeriod
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {f g : ℕ → X → ℂ} {U : Mat X} {v : X → ℂ}
variable {d n i j l m : ℕ} {z : ℂ}
variable {k : Fin (d+1)}

def mark (z : ℂ) (i : Fin (d+1)) : ℝ := 2 * (z * conj (BandClock.node i)).re

def raw (k : Fin (d+1)) (z : ℂ) (i : Fin (d+1)) : ℝ := mark z i - mark z k

def Minimum (k : Fin (d+1)) (z : ℂ) := ∀ i, 0 ≤ raw k z i

def mass (k : Fin (d+1)) (z : ℂ) := ∑ i, raw k z i

theorem choose (d : ℕ) (z : ℂ) : ∃ k : Fin (d+1), Minimum k z := by
  obtain ⟨k,_,e⟩ := exists_min_image (univ : Finset (Fin (d+1))) (mark z) univ_nonempty
  exact ⟨k,fun i => sub_nonneg.mpr (e i (mem_univ i))⟩

theorem split (k i : Fin (d+1)) (z : ℂ) :
    (raw k z i : ℂ) = z * conj (BandClock.node i) +
      conj z * BandClock.node i - (mark z k : ℂ) := by
  rw [raw,Complex.ofReal_sub,mark,← Complex.add_conj,map_mul,starRingEnd_self_apply]

theorem period (i : Fin (d+1)) : BandClock.node i ^ (d+1) = 1 := by
  rw [BandClock.node,pow_right_comm,(BandClock.primitive (Nat.succ_pos d)).pow_eq_one,one_pow]

theorem orthogonal (r : 0 < j) (p : j ≤ d) : ∑ i : Fin (d+1), BandClock.node i ^ j = 0 := by
  simpa [r.ne] using BandClock.characters (Nat.succ_pos d) (Nat.lt_succ_of_le p)

theorem edge (r : 0 < d) (p : j ≤ d) :
    ∑ i : Fin (d+1), conj (BandClock.node i) * BandClock.node i^j =
      if 1=j then ((d+1:ℕ):ℂ) else 0 := by
  simpa only [pow_one] using BandClock.characters (show 1 < d+1 by omega) (Nat.lt_succ_of_le p)

theorem wrap (p : j ≤ d) :
    ∑ i : Fin (d+1), BandClock.node i ^ (j+1) =
      if j=d then ((d+1:ℕ):ℂ) else 0 := by
  split
  · subst j
    simp [period]
  exact orthogonal (Nat.succ_pos _) (by omega)

end ClockNetwork.FullPeriod
