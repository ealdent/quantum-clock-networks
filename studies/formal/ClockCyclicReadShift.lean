import Formal.ClockCyclicReadPrivate

/-!
At successive doubled delays, the occupied Fourier modes move by disjoint blocks of length r. No approximation to the phase factors is needed.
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


def slice (d : ℕ) (w : Fin r → ℝ) (j : ℕ) :=
  ∑ k, (w k / (d:ℝ)) • ray (atom d (j*r+k.val))

theorem move (p : 0 < r) (q : 0 < m) (h : d = r*m) (i k : ℕ) (x : Site d) :
    ExchangeRead.phase (localClock d) (2*i*(π/m)) x * atom d k x = atom d (i*r+k) x := by
  obtain ⟨a,b⟩ := x
  by_cases v : a = b
  · subst b
    rw [BandClock.diagonal,BandClock.diagonal,pow_add]
    change spin ((a.val:ℝ)*(2*i*(π/m))) * _ = _
    rw [BandClock.character a (i*r),BandClock.tick,show (d:ℝ) = (r:ℝ)*m by exact_mod_cast h]
    congr 2
    push_cast
    field_simp
  rw [BandClock.cross a b _ v,BandClock.cross a b _ v,mul_zero]

theorem shifted_source (p : 0 < r) (q : 0 < m) (h : d = r*m) (w : Fin r → ℝ)
    (j : ℕ) :
    shifted (localClock d) (source d w) (2*j*(π/m)) = slice d w j := by
  have e (i : Fin r) :
      ExchangeRead.phase (localClock d) (2*j*(π/m)) * atom d i.val =
        atom d (j*r+i.val) := funext (move p q h j i.val)
  change rotate _ (ensemble (fun i => w i / (d:ℝ)) (fun i => atom d i.val)) = _
  rw [EnergyShell.evolve]
  simp only [e,ensemble,slice]

theorem inside (h : d = r*m) (i : Fin m) (k : Fin r) :
    i.val*r+k.val < d := by
  calc
    _ < (i.val+1)*r := by rw [add_mul,one_mul];omega
    _ ≤ m*r := Nat.mul_le_mul_right _ i.isLt
    _ = d := by rw [h,Nat.mul_comm]

theorem distinct {i j : ℕ} (u : i < j) (a b : Fin r) :
    (i:ℕ)*r+a.val ≠ (j:ℕ)*r+b.val := by
  have k := Nat.mul_le_mul_right r u
  rw [Nat.succ_mul] at k
  omega

end ClockNetwork.CyclicRead
