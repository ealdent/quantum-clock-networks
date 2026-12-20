import Formal.ClockLastSignalLimit

/-!
Conditional stability within the early-zero class. A small relative loss in the triangle forces both the return modulus and the accumulated phase near their optimal values.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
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
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

theorem excess (c : Coordinates f n w a b z) :
    let d := n+2
    let S := |(triangle f (n+1) (n+1)).im|
    S + S * (a-stay d)^2 ≤ LateSign.peak d := by
  dsimp only
  have l := c.nonneg
  rcases l.eq_or_lt with u | p
  · rw [c.signal,← u,zero_pow (by omega : n+2 ≠ 0)]
    simpa using (positive (show 0 < n+2 by omega)).le
  have e := (LateSign.tuning (show 0 < n+2 by omega)).1
  have h : |(triangle f (n+1) (n+1)).im| ≤
      (a+2*stay (n+2))*a^(n+2-1) := by
    refine (envelope c).trans ?_
    rw [show n+2-1=n+1 by omega,pow_succ' a (n+1),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_pos p 3]) (by positivity)
  refine le_trans (add_le_add (envelope c) ?_) (remainder (by omega) a p)
  rw [penalty,mul_comm _ ((a-stay (n+2))^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem stability (c : Coordinates f n w a b z) {δ : ℝ} (e : δ ≤ 1)
    (p : (1-δ) * LateSign.peak (n+2) ≤ |(triangle f (n+1) (n+1)).im|) :
    let d := n+2
    (1-δ)*(a-stay d)^2 ≤ δ ∧ 1-δ ≤ |(z^(n+1)).im| ∧
      ((triangle f (n+1) (n+1)).re-a^4)^2 ≤ (2*δ-δ^2) * LateSign.peak d ^ 2 := by
  dsimp only
  have h := positive (show 0 < n+2 by omega)
  have k := LateSign.bound (show 0 < n+2 by omega) a c.nonneg
  refine ⟨?_,?_,?_⟩
  · have r := excess c
    dsimp only at r
    apply (mul_le_mul_iff_left₀ h).mp
    linarith [mul_le_mul_of_nonneg_right p (sq_nonneg (a-stay (n+2)))]
  · rw [c.signal,← show 1-a^2=b^2 by linarith [c.law.norm]] at p
    apply (mul_le_mul_iff_left₀ h).mp
    rw [mul_comm |(z^(n+1)).im|]
    exact p.trans (mul_le_mul_of_nonneg_right k (abs_nonneg _))
  let y := triangle f (n+1) (n+1) - axis a
  have l : ‖y‖ ≤ LateSign.peak (n+2) := (circle c).le.trans k
  have b₀ := pow_le_pow_left₀ (norm_nonneg y) l 2
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at b₀
  simp only [y,Complex.sub_re,Complex.sub_im,center_re,center_im,sub_zero] at b₀
  have v := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr e) h.le) p 2
  rw [sq_abs] at v
  linarith

end ClockNetwork.LastSignal
