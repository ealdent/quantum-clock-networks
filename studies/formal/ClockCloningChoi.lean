import Formal.ClockCloningOrthogonal

/-!
The coefficient table of the successful completely positive map factors through at most two shifts. The diagonal weights are already fixed by the probability optimum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Unique

def choi (F : J → Matrix3 d) (i j k m u v : ZMod d) :=
  ∑ r, F r i j k * conj (F r m u v)

def coefficients (F : J → Matrix3 d) (a : ℝ) (s t : Shift d) :=
  ∑ r, (packet (F r) s).drift a * conj ((packet (F r) t).drift a)

variable {F : J → Matrix3 d}

theorem symmetry (s t : Shift d) :
    coefficients F a t s = conj (coefficients F a s t) := by
  simp [coefficients,map_sum,mul_comm]

theorem diagonal (h : 0 ≤ a) (g : Optimal F a) (s : Shift d) :
    coefficients F a s s = ((multiplicity s / Cloning.peak d a : ℝ):ℂ) := by
  rw [← fixed h g]
  simp only [coefficients,Complex.mul_conj,power,Piece.scale,Complex.ofReal_sum]

theorem supported (h : 0 ≤ a) (e : Line F a) (s t : Shift d) (y : coefficients F a s t ≠ 0) :
    (s = shiftAt d false ∨ s = shiftAt d true) ∧
      (t = shiftAt d false ∨ t = shiftAt d true) := by
  obtain ⟨r,_,g⟩ := exists_ne_zero_of_sum_ne_zero y
  obtain ⟨x,z⟩ := mul_ne_zero_iff.mp g
  exact ⟨necessary h e r x,necessary h e r (fun q => z (by rw [q,map_zero]))⟩

theorem factorization (h : 0 ≤ a) (e : Line F a) (i j k m u v : ZMod d) :
    choi F i j k m u v =
      coefficients F a (label i j k) (label m u v) *
        ((perEntry a (i-j) * perEntry a (m-u) : ℝ):ℂ) := by
  rw [choi,coefficients,sum_mul,Complex.ofReal_mul]
  exact sum_congr rfl fun r _ => by
    rw [specified h e r i j k,specified h e r m u v,map_mul,Complex.conj_ofReal]
    ring

theorem trace_out (i l : ZMod d) :
    ∑ r, innerColumn (F r) i l = ∑ k, ∑ j, choi F i j k l j k := by
  unfold innerColumn choi
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_comm

end Unique

end ClockNetwork.Cloning
