import Formal.ClockReturnTwistCircle

/-!
An input phase i on the last numbered mode converts the real gate into a latest-detection example. The phase-free gate alone has no detectable sign.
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

local instance (priority := 2000) (n : ℕ) : DecidableEq (Space n) :=
  fun i j => Classical.propDecidable (i=j)

theorem untwisted (n : ℕ) (a b : ℝ) : twisted n a b 1 = step n a b (-1) := by
  have h : atLast n 1 = fun _ => 1 := by
    funext i
    cases i <;> simp [atLast]
  rw [twisted,h]
  have k : ∀ {Y : Type} [Fintype Y], diagonal (fun _ : Y => (1:ℂ)) = 1 := by
    intros
    ext i j
    rw [Matrix.one_apply]
    by_cases z : i=j <;> simp [diagonal,z]
  rw [k]
  exact Matrix.mul_one _

theorem real_hidden (n : ℕ) (h : a^2+b^2=1) :
    RayFrame.Same (LateSign.orbit n a b (-1))
      (SignWindow.run (step n a b (-1))ᴴ (start n)) := by
  have p : Complex.normSq (1:ℂ)=1 := map_one _
  have u := valid n h p
  have q := (LastWindow.dichotomy (SignWindow.clock u (LateSign.ready _))
    (opposite u (LateSign.ready _)) (SignWindow.mirror u (LateSign.ready _))
    (LateSign.size n).le (by omega) (zeros n a b p)).mpr
    (by rw [← path,signal n h p,Complex.one_im,mul_zero])
  rw [untwisted] at q
  exact q

theorem delayed (n : ℕ) (h : a^2+b^2=1) (p : 0 < a) (r : 0 < b)
    (k : Complex.normSq w = 1) :
    (∀ m, Direction (twisted n a b w) (start n) m ↔ 2*(n+2)-1 ≤ m) ↔ w.im ≠ 0 := by
  rw [LastWindow.threshold (valid n h k) (LateSign.ready _) (LateSign.size n) (by omega)]
  change Witness (path n a b w) (n+1) ↔ _
  rw [Witness,and_iff_right (zeros n a b k),signal n h k,LastSignal.radius,
    show 1-a^2=b^2 by linarith,mul_ne_zero_iff,neg_ne_zero,and_iff_right (by positivity)]

theorem quarter_turn (n : ℕ) (h : a^2+b^2=1) (p : 0 < a) (r : 0 < b) :
    (∀ m, Direction (twisted n a b Complex.I) (start n) m ↔ 2*(n+2)-1 ≤ m) ∧
    (triangle (path n a b Complex.I) (n+1) (n+1)).im = -(b^2*a^(n+2)) := by
  have e : Complex.normSq Complex.I = 1 := by simp
  refine ⟨(delayed n h p r e).mpr (by simp),?_⟩
  rw [signal n h e,Complex.I_im,mul_one,LastSignal.radius,show 1-a^2=b^2 by linarith]

end ClockNetwork.ReturnTwist
