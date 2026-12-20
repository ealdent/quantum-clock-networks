import Formal.ClockCircleStabilityEnvelope

/-!
With nonnegative moments the deficit is bounded above even without a lower bound on diagonal mass. Compare the rational functions before integration.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircleStability
open Readout Resonance Register Offset Apparatus Grouped

open Real PhaseCircle
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {v b : J → ℝ} {m n k : ℕ} {u t x : ℝ}
open ToneRead (spin)
open scoped ComplexConjugate


theorem rest (h : 1 < u) (g : ∀ i, 0 ≤ w i) (z : Admissible m v b)
    (c : ∑ i, w i = ∑ j, v j) :
    (u-1)*(residual w a u m - residual v b u m) ≤ excess m w a := by
  have x := (le_div_iff₀' (sub_pos.mpr h)).mp (PhaseCircle.all (a:=a) h g m)
  have y := (div_le_iff₀' (sub_pos.mpr h)).mp
    (by rw [mul_div_assoc];exact diagonal (a:=b) h z.weights m :
      atom v b * (m:ℝ)^2 / (u-1) ≤ residual v b u m)
  have r := mul_le_mul_of_nonneg_left z.diagonal (Nat.cast_nonneg m)
  rw [excess,c]
  linarith only [x,y,r]

theorem rational (h : 1 < u) (p : 2 ≤ m) (g : ∀ i, 0 ≤ w i)
    (j : Positive m w a) (e : Rule m v b) (z : Admissible m v b)
    (c : ∑ i, w i = ∑ j, v j) :
    2*(u+1)*((u-1)*(pole w a u - pole v b u)) ≤ excess m w a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' p
  have s := shorter h j e c
  have r : 0 ≤ excess (n+2) w a := sub_nonneg.mpr (PhaseCircle.lower j le_rfl)
  have y := mul_le_mul_of_nonneg_right (ratio h n) r
  apply le_of_mul_le_mul_left _ (positive h.le (by omega : 0 < n+2))
  suffices v₀ : (u-1)*(kernel u (n+2)*(pole w a u - pole v b u)) ≤
      (1+(u-1)*kernel u n)*excess (n+2) w a by
    linarith only [y,mul_le_mul_of_nonneg_left v₀ (by linarith only [h] : 0 ≤ 2*(u+1))]
  rw [mul_sub (kernel u (n+2)),split_pole,split_pole]
  unfold difference at s
  linarith only [rest (a:=a) h g z c,mul_le_mul_of_nonneg_left s (sub_nonneg.mpr h.le)]

theorem reverse (h : t ≠ 0) (p : 2 ≤ m) (g : ∀ i, 0 ≤ w i) (j : Positive m w a)
    (e : Rule m v b) (z : Admissible m v b) (c : ∑ i, w i = ∑ j, v j) :
    4*(1+t^2)*(curve v b t - curve w a t) ≤ excess m w a := by
  have r : 1 < 1+2*t^2 := by linarith only [sq_pos_of_ne_zero h]
  rw [relation _ _ h,relation _ _ h,c]
  exact le_trans (le_of_eq (by ring)) (rational r p g j e z c)

end ClockNetwork.CircleStability
