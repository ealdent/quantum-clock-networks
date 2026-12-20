import Formal.ClockLateSignEcho

/-!
For the first two traversals only edges between the two halves can carry phase. Reuse the same power of the phase on corresponding positions, proving exact frame indistinguishability.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)

def correction (t : ℕ) (z : ℂ) (j : ℕ) := (z^2)^(j%t)

theorem correct_lag (h : a^2+b^2=1) (k : Complex.normSq z = 1)
    (q : i ≤ n) :
    echo n a b z (n+1+i) = (z^2)^i * conj (echo n a b z (n+1+i)) := by
  cases i with
  | zero => simp [return_value]
  | succ i =>
    have w : (z^2)^(i+1) * conj (z^(i+1)) = z^(i+1) := by
      rw [map_pow,← mul_pow,show z^2 * conj z = z by
        rw [pow_two,mul_assoc,Complex.mul_conj,k,Complex.ofReal_one,mul_one]]
    rw [second h z (by omega),empty (by omega : 0 < i+1) q,mul_zero,zero_add,
      map_mul,map_mul,map_pow,map_pow,map_neg,Complex.conj_ofReal,Complex.conj_ofReal]
    rw [mul_left_comm,w]

theorem reuse (h : Complex.normSq z = 1) (a : i+t+j < 2*t) :
    conj (correction t z i) * correction t z (i+(t+j)) = (z^2)^j := by
  have b : i < t := by omega
  have e : i+j < t := by omega
  have c : Complex.normSq ((z^2)^i) = 1 := by rw [map_pow,map_pow,h,one_pow,one_pow]
  rw [correction,correction,Nat.mod_eq_of_lt b,show i+(t+j) = i+j+t by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt e,pow_add,← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self,c,Complex.ofReal_one,one_mul]

theorem fit_forward (h : a^2+b^2=1) (k : Complex.normSq z = 1)
    (p : i+j < 2*(n+1)) :
    let f := orbit n a b z
    let g := SignWindow.run (step n a b z).conjTranspose (start n)
    Agrees f g (correction (n+1) z) i (i+j) := by
  dsimp only
  rw [lag_eq (source n h k) (opposite (valid n h k) (ready n)),backwards]
  change echo n a b z j = _ * conj (echo n a b z j)
  rcases eq_or_ne j 0 with rfl|w
  · have e : Complex.normSq (correction (n+1) z i) = 1 := by
      rw [correction,map_pow,map_pow,k,one_pow,one_pow]
    rw [initial,add_zero,← Complex.normSq_eq_conj_mul_self,e,map_one,
      Complex.ofReal_one,one_mul]
  rcases lt_or_ge j (n+1) with m|m
  · rw [empty (by omega : 0 < j) (by omega),map_zero,mul_zero]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le m
  rw [reuse k (by omega)]
  exact correct_lag h k (by omega)

end ClockNetwork.LateSign
