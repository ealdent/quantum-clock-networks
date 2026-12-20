import Formal.ClockLastSignalDeficit

/-!
A unit number has imaginary part of magnitude one precisely at the two points in quadrature. At the universal optimum the first-return magnitude must also attain its unique scalar maximum.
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

theorem vertical (h : Complex.normSq z = 1) : |z.im| = 1 ↔ z = Complex.I ∨ z = -Complex.I := by
  constructor
  · intro j
    rw [Complex.normSq_apply] at h
    have r : z.re = 0 := by nlinarith [sq_abs z.im]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp j with k|k
    · exact Or.inl (Complex.ext r k)
    exact Or.inr (Complex.ext (by simp [r]) (by simp [k]))
  rintro (rfl|rfl) <;> simp

theorem vertical_bound (h : Complex.normSq z = 1) : |z.im| ≤ 1 := by
  have e := Complex.abs_im_le_norm z
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith

theorem envelope (c : Coordinates f n w a b z) :
    |(triangle f (n+1) (n+1)).im| ≤ (1-a^2) * a^(n+2) := by
  have j := c.nonneg
  rw [c.signal,show 1-a^2=b^2 by linarith [c.law.norm]]
  exact mul_le_of_le_one_right (by positivity)
    (vertical_bound (by rw [map_pow,c.law.unit,one_pow]))

theorem maximum (c : Coordinates f n w a b z) :
    |(triangle f (n+1) (n+1)).im| ≤ LateSign.peak (n+2) :=
  (envelope c).trans (LateSign.bound (show 0 < n+2 by omega) a c.nonneg)

theorem tight (c : Coordinates f n w a b z) :
    |(triangle f (n+1) (n+1)).im| = LateSign.peak (n+2) ↔
      a = stay (n+2) ∧ b = leak (n+2) ∧
        (z^(n+1) = Complex.I ∨ z^(n+1) = -Complex.I) := by
  have q := vertical (z:=z^(n+1)) (by rw [map_pow,c.law.unit,one_pow])
  rw [← q]
  constructor
  · intro e
    have i : a = stay (n+2) := by
      by_contra d
      exact (strict (show 0 < n+2 by omega) _ c.nonneg d).not_ge (e ▸ envelope c)
    have v := LateSign.tuning (show 0 < n+2 by omega)
    have j : b = leak (n+2) := by
      have l := c.law.norm
      rw [i] at l
      nlinarith [v.2.2.1,v.2.1,c.law.leak]
    refine ⟨i,j,?_⟩
    rw [c.signal,i,j] at e
    have r := (positive (show 0 < n+2 by omega)).ne'
    exact mul_left_cancel₀ r (e.trans (mul_one _).symm)
  rintro ⟨i,j,k⟩
  rw [c.signal,i,j,k,mul_one]
  rfl

end ClockNetwork.LastSignal
