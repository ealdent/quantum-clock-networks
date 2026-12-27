import Formal.ClockLampProfileReserve

/-!
Use different fractions of the positive and negative signals.
A common small numerator keeps all fractions positive, including
in bins with exactly zero requested difference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]

theorem allocate {x u v : J → ℝ} {p : ℝ} (z : J) (b : ∑ i, x i = 0)
    (h : amount x < p) (r : ∀ i, p ≤ u i) (s : ∀ i, p ≤ -v i) :
    ∃ l m : LampFrame.Draw J, ∀ i, i ≠ z → l.prob i * u i + m.prob i * v i = x i := by
  let η := (p - amount x)/(Fintype.card J + 1)
  have d : 0 < η := div_pos (sub_pos.mpr h) (by positivity)
  have e : amount x + Fintype.card J*η < p := by
    have f : ((Fintype.card J:ℝ)+1)*η = p-amount x :=
      mul_div_cancel₀ _ (by positivity)
    linarith
  have t := (nonnegative x).trans_lt h
  obtain ⟨l,a,c,g⟩ := reserve z (fun i => le_max_right _ _) (rises b) r t d e
  obtain ⟨m,y,w,k⟩ := reserve (u:=-v) z (fun i => le_max_right _ _) (falls b) s t d e
  refine ⟨⟨l,a,c⟩,⟨m,y,w⟩,fun i j => ?_⟩
  have o : rise x i - rise (-x) i = x i := by
    rw [rise,rise,Pi.neg_apply]
    rcases le_total 0 (x i) with f|f
    · rw [max_eq_left f,max_eq_right (neg_nonpos.mpr f),sub_zero]
    rw [max_eq_right f,max_eq_left (neg_nonneg.mpr f),zero_sub,neg_neg]
  change l i*u i+m i*v i = _
  have f := k i j
  rw [Pi.neg_apply,mul_neg] at f
  unfold rise at o
  linarith only [g i j,o,f]

theorem missing [DecidableEq J] {x y : J → ℝ} (z : J)
    (g : ∑ i, x i = ∑ i, y i) (e : ∀ i, i ≠ z → x i = y i) : x = y := by
  funext i
  by_cases t : i = z
  · subst i
    rw [← add_sum_erase _ _ (mem_univ z),← add_sum_erase _ y (mem_univ z),
      sum_congr (rfl : univ.erase z = _) (fun i h => e i (mem_erase.mp h).1)] at g
    exact add_right_cancel g
  exact e i t

end ClockNetwork.LampProfile
