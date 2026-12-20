import Formal.ClockReturnTwistGauge

/-!
The input phase itself parameterizes the endpoint circle, with no root in the final formula. Real inputs give zero signal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ReturnTwist
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z w q : ℂ} {n m i j t : ℕ}
open LastForm (Carries Equivalent)
open LastWindow (Witness Gap)
open LateSign (Space ket step start extra triangle)

open LastSignal (axis radius)

def path (n : ℕ) (a b : ℝ) (w : ℂ) :=
  SignWindow.run (twisted n a b w) (start n)

theorem root (n : ℕ) (u : Complex.normSq w = 1) :
    ∃ q : ℂ, Complex.normSq q = 1 ∧ q^(n+1) * w = 1 := by
  have p : ‖w‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at u
    nlinarith [norm_nonneg w]
  obtain ⟨q,h,e⟩ := LastWindow.turn_real w (show 0 < n+1 by omega)
  rw [p,Complex.ofReal_one] at e
  exact ⟨q,h,e⟩

theorem zeros (n : ℕ) (a b : ℝ) (u : Complex.normSq w = 1) :
    Gap (path n a b w) (n+1) := by
  obtain ⟨_,h,e⟩ := root n u
  exact ((gauge a b h e).gap (n+1)).mp (fun i p r => LateSign.quiet _ _ _ p (by omega))

theorem angle_value (p : Complex.normSq q = 1) (h : q^(n+1) * w = 1) :
    (-1:ℂ)^n * conj ((-q)^(n+1)) = -w := by
  have r : conj (q^(n+1)) = w := by
    calc
      _ = conj (q^(n+1)) * (q^(n+1) * w) := by rw [h,mul_one]
      _ = _ := by rw [← mul_assoc,LastWindow.cancel p,one_mul]
  rw [neg_eq_neg_one_mul q,mul_pow,map_mul,r,map_pow,map_neg,map_one,
    ← mul_assoc,← pow_add,show n+(n+1)=2*n+1 by omega,pow_succ,pow_mul]
  simp

theorem circle (n : ℕ) (h : a^2+b^2=1) (u : Complex.normSq w = 1) :
    triangle (path n a b w) (n+1) (n+1) =
      axis a - (radius (n+2) a : ℂ) * w := by
  obtain ⟨q,p,e⟩ := root n u
  rw [path,← (gauge a b p e).product,← LateSign.orbit,LastSignal.splitter n h,
    angle_value p e,mul_neg,sub_eq_add_neg]

theorem signal (n : ℕ) (h : a^2+b^2=1) (u : Complex.normSq w = 1) :
    (triangle (path n a b w) (n+1) (n+1)).im = -radius (n+2) a * w.im := by
  rw [circle n h u,Complex.sub_im,LastSignal.center_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,zero_sub,neg_mul]

end ClockNetwork.ReturnTwist
