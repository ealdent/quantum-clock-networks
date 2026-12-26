import ClockFlow.Lift

/-! The late record bound from a reversible dilation of the excited
band, zero-mode pieces and separation of powers. -/
noncomputable section
namespace ClockFlow.Prediction.Lift
open Module Filter Topology Sustained
variable {E Y ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {q : ℝ}
    (P : Lift E Y ι) (p : 0 < q) (h : q < 1)

def rewind (n : ℕ) : E →L[ℝ] Y :=
  P.L.comp (P.shift (-(n:ℤ))).toContinuousLinearEquiv.toContinuousLinearMap

theorem lower (i : ι) (n j : ℕ) (k : j ≤ n) :
    P.rewind n ((P.mirror p h).reflect n ((P.mirror p h).v i j)) =
      (2:ℝ) • Distance.act P.T (n-j) (P.L (P.v i)) := by
  rw [Mirror.reflect_def,(P.mirror p h).flip i n j (by omega)]
  change P.L (P.shift (-(n:ℤ))
    (P.shift j (P.v i)+P.shift (↑(2*n-j:ℕ)) (P.v i))) = _
  rw [map_add,map_add,P.add,P.add,show -(n:ℤ)+j = -(↑(n-j:ℕ):ℤ) by omega,
    show -(n:ℤ)+↑(2*n-j:ℕ)=↑(n-j:ℕ) by omega,
    ← P.fixed i,← P.invert,P.project,P.fixed,P.read,two_smul]

structure Detectors (P : Lift E Y ι) (q : ℝ) where
  g : ι → Y
  B : ℕ → Y →L[ℝ] Y
  base : ∀ i, P.T (g i) = pole q • g i
  bounded : ∀ n, Distance.detector (B n).toLinearMap
  apart : ∀ i n k, k ≤ n → B n ((P.T^k) (g i+P.L (P.v i))) = 0

variable {P} (D : Detectors P q)

def Detectors.port (D : Detectors P q) (p : 0 < q) (h : q < 1) :
    Port (P.mirror p h) Y where
  T := P.T
  e i := P.L (P.v i)
  g := D.g
  B := D.B
  L := P.rewind
  stationary := D.base
  bounded := D.bounded
  apart := D.apart
  lifted := P.lower p h
  contract n z := (P.norm _).trans_eq ((P.shift (-(n:ℤ))).norm_map z)

include p h

theorem late [CompleteSpace E] (i : ι) {c : ℝ} (k : 2*‖P.v i‖^2 < c) :
    ∀ᶠ n in atTop, ‖D.B n (D.g i)‖^2 / (q^n)^2 < c := by
  apply (D.port p h).ceiling
  change 2*‖P.shift (↑(0:ℕ)) (P.v i)‖^2 < c
  rwa [Nat.cast_zero,P.zero]

theorem forced [CompleteSpace E] (i : ι) (k : ∀ r < 2*‖P.v i‖^2,
    ∃ᶠ n in atTop, r < ‖D.B n (D.g i)‖^2 / (q^n)^2) (j : ι) (m : ℕ) :
    inner ℝ (P.v i) (P.shift m (P.v j)) = q^m * inner ℝ (P.v i) (P.v j) := by
  have base (l : ι) : (P.mirror p h).v l 0 = P.v l := by
    change P.shift (↑(0:ℕ)) (P.v l) = _
    rw [Nat.cast_zero,P.zero]
  have z := (D.port p h).equality i (by rw [base]; exact k)
  have w := z.2 j m
  rw [base,base] at w
  exact w

end ClockFlow.Prediction.Lift
