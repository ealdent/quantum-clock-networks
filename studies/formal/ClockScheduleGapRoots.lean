import Formal.ClockScheduleGapQuadratic

/-!
A nontrivial m-th root is at distance at least 2/m from one. Bound the length of a geometric sum at any live Fourier pair without numerical trigonometry.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ScheduleGap
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site band)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] {m d r n : ℕ}
variable {z : I → J → ℂ} {i j : J} {x y : I}
variable {A : Fin m → Fin d → ℂ} {k l : Fin d}
variable {a b c f : ℂ} {B : ℝ}
variable {G : Fin d → ℝ} {u v w y' : Fin d} {τ : Fin m → ℝ} {N D : ℕ}
open QuadraticLadder (left)
variable {L : ℕ}


theorem root (p : 0 < m) (v : ‖a‖ = 1) (x : a^m = 1) (y : a ≠ 1) :
    2 ≤ (m:ℝ)*‖a-1‖ := by
  have z : ∑ j ∈ range m, a^j = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr y)
    rw [mul_geom_sum,x,sub_self]
  have g : (m:ℝ) ≤ (∑ j ∈ range m, (j:ℝ))*‖a-1‖ := by
    calc
      _ = ‖∑ j ∈ range m, (a^j-1)‖ := by simp [sum_sub_distrib,z]
      _ ≤ _ := by
        rw [sum_mul]
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        simpa only [one_pow] using power v (norm_one (α:=ℂ)) i
  have u : (∑ j ∈ range m, (j:ℝ))*2 ≤ (m:ℝ)*m := by
    rw [← Nat.cast_sum]
    exact_mod_cast (sum_range_id_mul_two m).le.trans
      (Nat.mul_le_mul_left m (Nat.sub_le m 1))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr p : (0:ℝ)<m)
  linarith only [g,mul_le_mul_of_nonneg_right u (norm_nonneg (a-1))]

theorem geom (q : 0 < m) (v : ‖a‖ = 1) (x : (a^r)^m = 1) (y : a^r ≠ 1) :
    1 ≤ (m:ℝ)*‖∑ k ∈ range r, a^k‖ := by
  have e := root q (by rw [norm_pow,v,one_pow]) x y
  rw [← mul_geom_sum,norm_mul] at e
  have z : ‖a-1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [v,norm_one];norm_num)
  have u := mul_le_mul_of_nonneg_right z
    (show 0 ≤ (m:ℝ)*‖∑ k ∈ range r, a^k‖ by positivity)
  linarith only [e,u]

end ClockNetwork.ScheduleGap
