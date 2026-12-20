import Formal.ClockBandDetuneResult
import Formal.ClockDualToneAffinity

/-!
For the two outcomes of an arbitrary effect, control
the real cross term by the geometric mean of the two
probabilities. No orthogonality assumptions on the inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseAccuracy
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {u : Z → ℂ} {e : Z → ℂ} {α β γ x y : ℝ}
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


theorem cross (h : Effect T) (u v : Z → ℂ) :
    (dot u (T v)).re ≤ √(mean T u) * √(mean T v) := by
  have a := h.lower u
  have b := h.lower v
  rcases b.eq_or_lt with e|g
  · have y := Batch.zero_of_weight (le_antisymm ((yes h v).trans_eq e.symm) (weight_nn _))
    rw [y,← e]
    simp [dot]
  let x := (dot u (T v)).re
  let p := mean T v
  have c : (dot v (T u)).re = x := by rw [h.herm v u,← dual,Complex.conj_re]
  have r := h.lower ((p:ℂ) • u - (x:ℂ) • v)
  simp only [mean,map_sub,map_smul,dot_sub_r,dot_sub_l,dot_scale_l,dot_scale_r,
    Complex.conj_ofReal,Complex.sub_re,Complex.re_ofReal_mul,c] at r
  have k : p * x^2 ≤ p * (mean T u * p) := by
    unfold p x at *
    unfold mean at *
    linarith only [r]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt a,sq_sqrt b]
  exact le_of_mul_le_mul_left k g

theorem sum_cross (h : Effect T) (u v : I → Z → ℂ) :
    ∑ k, (dot (u k) (T (v k))).re ≤
      √(∑ k, mean T (u k)) * √(∑ k, mean T (v k)) := by
  refine (sum_le_sum (fun k _ => cross h (u k) (v k))).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (sum_nonneg (fun k _ => h.lower (u k))),
    sq_sqrt (sum_nonneg (fun k _ => h.lower (v k)))]
  simpa only [sq_sqrt (h.lower _)] using
    sum_mul_sq_le_sq_mul_sq univ (fun k => √(mean T (u k))) (fun k => √(mean T (v k)))

end ClockNetwork.PhaseAccuracy
