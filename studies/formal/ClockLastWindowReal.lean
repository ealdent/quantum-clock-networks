import Formal.ClockLastWindowModel

/-!
If the accumulated phase is real, all the return amplitudes become real in a single further choice of step phase. The proof uses the recurrence at all lags.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

theorem periodic (k : Complex.normSq z = 1) (e : conj (z^t) = z^t) :
    (z^2)^t = 1 := by
  rw [← pow_mul,mul_comm, pow_mul,pow_two]
  exact (show z^t * z^t = 1 by simpa only [e] using cancel k t)

theorem real_lags (h : a^2+b^2 = 1) (k : Complex.normSq z = 1)
    (e : conj (z^(n+1)) = z^(n+1)) (i : ℕ) :
    echo n a b z i = (z^2)^i * conj (echo n a b z i) := by
  have p := periodic k e
  have j₀ : z^2 * conj z = z := by
    rw [pow_two,mul_assoc,Complex.mul_conj,k,Complex.ofReal_one,mul_one]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_trichotomy i (n+1) with r|rfl|r
    · rcases Nat.eq_zero_or_pos i with rfl|q
      · rw [LateSign.initial,pow_zero,map_one,one_mul]
      rw [LateSign.empty q (show i ≤ n by omega),map_zero,mul_zero]
    · rw [LateSign.return_value,p,Complex.conj_ofReal,one_mul]
    obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le (show n+2 ≤ i by omega)
    have v := LateSign.recurrence n j h z
    dsimp only at v
    have t := ih (n+1+j) (by omega)
    rw [pow_add,p,one_mul] at t
    rw [show i = n+1+(j+1) by omega,v,pow_add,p,one_mul,
      map_add,map_mul,map_mul,map_sub,map_mul,Complex.conj_ofReal]
    have d : (z^2)^(j+1) * conj z = z * (z^2)^j := by
      rw [pow_succ,mul_assoc,j₀,mul_comm]
    have r₁ := ih (j+1) (by omega)
    have r₂ := ih j (by omega)
    rw [mul_add,← mul_assoc _ (conj z),d,mul_left_comm _ (a:ℂ),← r₁,
      mul_assoc z ((z^2)^j),mul_sub ((z^2)^j),← r₂,mul_left_comm ((z^2)^j) (a:ℂ),← t]

end ClockNetwork.LastWindow
