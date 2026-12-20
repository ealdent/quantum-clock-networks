import Formal.ClockNearSignSilent

/-!
Sharp d+1 bound in every dimension when adjacent states overlap. A three-date witness at the endpoint has exactly the same strength as for the other gate arrangement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.NearSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open LateSign (Space head start extra ket gate cycle mode triangle sample)

theorem signal (n : ℕ) (b : ℝ) (p : 0 < a) :
    |(triangle (orbit n a b) (n+1) 1).im| = b^2 * a^(n+2) := by
  change |(echo n a b (n+1) * echo n a b 1 * conj (echo n a b (n+2))).im| = _
  rw [short _ _ le_rfl,short _ _ (by omega),long,pow_one,← pow_succ,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,
    Complex.ofReal_re,Complex.conj_im,Complex.add_im,Complex.ofReal_im,zero_add,
    Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Complex.ofReal_re,Complex.I_im,
    mul_one,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < a^(n+2)),
    abs_of_nonneg (sq_nonneg b),mul_comm]

theorem threshold (n m : ℕ) (h : a^2+b^2=1) (p : 0 < a) (q : 0 < b) :
    Direction (step n a b) (extra n) m ↔ n+2+1 ≤ m := by
  refine ⟨fun e => by
    by_contra t
    exact silent h (by omega) e,fun e => ?_⟩
  apply LateSign.reveal (source n h) (opposite (valid n h) (ready n))
    (SignWindow.mirror (valid n h) (ready n)) (i:=n+1) (j:=1) (by omega)
  apply abs_pos.mp
  rw [signal n b p]
  positivity

theorem three (n : ℕ) (h : a^2+b^2=1) (p : 0 < a) :
    CycleMaximum.Exact (sample (orbit n a b) (n+1) 1)
      (sample (SignWindow.run (step n a b).conjTranspose (extra n)) (n+1) 1)
      (1/2 + b^2 * a^(n+2) / Real.sqrt 3) := by
  rw [← signal n b p]
  exact LateSign.odds (source n h) (opposite (valid n h) (ready n))
    (SignWindow.mirror (valid n h) (ready n)) _ _

theorem sharp (d : ℕ) (b : 2 ≤ d) :
    ∃ (X : Type) (_ : Fintype X) (U : Mat X) (x : X → ℂ),
      Fintype.card X = d ∧ BasisChange U ∧ dot x x = 1 ∧
      (∀ i < d, ∀ j < d, dot (SignWindow.run U x i) (SignWindow.run U x j) ≠ 0) ∧
      (∀ m, Direction U x m ↔ d+1 ≤ m) ∧
      CycleMaximum.Exact (sample (SignWindow.run U x) (d-1) 1)
        (sample (SignWindow.run U.conjTranspose x) (d-1) 1)
        (1/2 + LateSign.peak d / Real.sqrt 3) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [add_comm 2]
  obtain ⟨p,q,h,_⟩ := LateSign.tuning (show 0 < n+2 by omega)
  exact ⟨Space n,inferInstance,_,_,LateSign.size n,valid n h,ready n,
    fun _ s _ t => overlaps h p s t,fun m => threshold n m h p q,three n h p⟩

end ClockNetwork.NearSign
