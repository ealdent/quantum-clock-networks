import Formal.ClockLastSignalCircle

/-!
For every allowed first-return modulus the entire circle is attained, including the collapsed boundary circles. The two real points are undetectable in the discrete experiment.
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

theorem phase_choice (n : ℕ) (p : Complex.normSq w = 1) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ (-1 : ℂ)^n * conj (z^(n+1)) = w := by
  have v : ‖w‖ = 1 := by rw [Complex.normSq_eq_norm_sq] at p; nlinarith [norm_nonneg w]
  obtain ⟨z,k,h⟩ := LastWindow.turn_real (((-1:ℂ)^n) * w) (show 0 < n+1 by omega)
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,v,one_mul,Complex.ofReal_one] at h
  have j : (-1:ℂ)^n * w = conj (z^(n+1)) := by
    calc
      _ = conj (z^(n+1)) * z^(n+1) * ((-1:ℂ)^n * w) := by
        rw [LastWindow.cancel k,one_mul]
      _ = _ := by rw [mul_assoc,h,mul_one]
  refine ⟨z,k,?_⟩
  rw [← j,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

theorem attain_circle (n : ℕ) (x₀ : 0 ≤ a) (x₁ : a ≤ 1) (p : Complex.normSq w = 1) :
    ∃ (U : Mat (LateSign.Space n)) (x : LateSign.Space n → ℂ),
      BasisChange U ∧ dot x x = 1 ∧ Gap (SignWindow.run U x) (n+1) ∧
      lag (SignWindow.run U x) (n+1) = (a:ℂ) ∧
      triangle (SignWindow.run U x) (n+1) (n+1) =
        axis a + (radius (n+2) a : ℂ) * w := by
  obtain ⟨z,k,e⟩ := phase_choice n p
  let b := Real.sqrt (1-a^2)
  have r : a^2+b^2=1 := by
    unfold b
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-a^2)]
    ring
  refine ⟨LateSign.step n a b z,LateSign.start n,LateSign.valid _ r k,LateSign.ready n,
    fun i j h => LateSign.quiet _ _ _ j (by omega),LateSign.returns ..,?_⟩
  exact (splitter n r z).trans (by rw [e])

theorem observable (c : Coordinates f n w a b z) :
    |(triangle f (n+1) (n+1)).im| = LateSign.peak (n+2) ↔
      ‖lag f (n+1)‖ = stay (n+2) ∧
      (triangle f (n+1) (n+1)).re = ‖lag f (n+1)‖^4 := by
  rw [← c.first,← vertical_iff c]
  have r (q : a = stay (n+2)) : radius (n+2) a = LateSign.peak (n+2) := by
    have e := (LateSign.tuning (show 0 < n+2 by omega)).2.2.1
    rw [radius,q,show 1-stay (n+2)^2 = leak (n+2)^2 by linarith]
    rfl
  constructor
  · intro e
    have h := ((tight c).mp e).1
    exact ⟨h,e.trans (r h).symm⟩
  rintro ⟨h,e⟩
  exact e.trans (r h)

end ClockNetwork.LastSignal
