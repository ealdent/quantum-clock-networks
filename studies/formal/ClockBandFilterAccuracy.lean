import Formal.ClockBandFilterConvolution

/-!
At every allowed mode ratio the desired amplitude is
bounded below uniformly. Use a trigonometric bound and
a simpler polynomial estimate of the loss.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandFilter
open Readout Resonance Register Offset Apparatus Grouped

open BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}


def pass (d r : ℕ) := cos (arc d r) ^ r

theorem transmitted (h : 4*r ≤ d) (m l : Fin r) :
    pass d r ≤ ‖filterValue d r (ratio d m l)‖ := by
  have p := Nat.zero_lt_of_lt m.isLt
  obtain ⟨k,u⟩ := index d m l
  rw [split,norm_prod]
  have a : pass d r = ∏ _ : Fin r, cos (arc d r) := by simp [pass]
  rw [a]
  refine prod_le_prod (fun _ _ => floor_nn p h) fun j _ => ?_
  exact (floor_le h k).trans (u ▸ gain (key_nn h j) (unit d m l))

theorem accuracy (h : 4*r ≤ d) (m l : Fin r) :
    pass d r ^ 2 ≤ Complex.normSq (filterValue d r (ratio d m l)) := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (pow_nonneg (floor_nn (Nat.zero_lt_of_lt m.isLt) h) _)
    (transmitted h m l) 2

theorem loss (d r : ℕ) : 1 - r * arc d r ^ 2 ≤ pass d r ^ 2 := by
  have b : -2 ≤ -(sin (arc d r) ^ 2) := by
    nlinarith [sin_sq_add_cos_sq (arc d r),sq_nonneg (cos (arc d r))]
  have k : sin (arc d r) ^ 2 ≤ arc d r ^ 2 := sq_le_sq.mpr abs_sin_le_abs
  rw [pass,← pow_mul,mul_comm r, pow_mul,cos_sq',sub_eq_add_neg (1:ℝ) (sin _ ^ 2)]
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg r : (0:ℝ) ≤ r)])
    (one_add_mul_le_pow b r)

end ClockNetwork.BandFilter
