import Formal.ClockFidelity

/-!
Replace a complex vector by its Euclidean length. The result is a
nonnegative real embedded in ℂ. This contracts every squared difference,
even if the coordinates in the two vectors have been matched by a permutation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Readout

variable {X : Type} [Fintype X]

def radius (u : X → ℂ) : ℂ := Real.sqrt (weight u)

theorem positive (u : X → ℂ) : 0 ≤ weight u :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem radius_sq (u : X → ℂ) : Complex.normSq (radius u) = weight u := by
  simp only [radius, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (positive u)]

theorem radius_scale (u : X → ℂ) (c : ℂ) :
    radius (fun x => c * u x) = (‖c‖:ℂ) * radius u := by
  rw [radius, weight_scale, ← Complex.sq_norm, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _),Complex.ofReal_mul,radius]

theorem radius_reindex (u : X → ℂ) (e : X ≃ X) :
    radius (fun x => u (e x)) = radius u := by
  unfold radius weight
  rw [Equiv.sum_comp e (fun i => Complex.normSq (u i))]

theorem shorter (u v : X → ℂ) :
    Complex.normSq (radius u - radius v) ≤ weight (fun x => u x - v x) := by
  have a := cauchy v u
  rw [← Complex.sq_norm, mul_comm] at a
  have b : (dot v u).re ≤ Real.sqrt (weight u) * Real.sqrt (weight v) := by
    rw [← Real.sqrt_mul (positive _)]
    exact (Complex.re_le_norm _).trans ((Real.le_sqrt (norm_nonneg _) (mul_nonneg
      (positive _) (positive _))).mpr a)
  have e := difference u v 1
  simp only [one_mul, map_one] at e
  rw [e,radius,radius,← Complex.ofReal_sub,Complex.normSq_ofReal]
  nlinarith [Real.sq_sqrt (positive u),Real.sq_sqrt (positive v)]

theorem matching (u v : X → ℂ) (e : X ≃ X) :
    Complex.normSq (radius u - radius v) ≤ ∑ x, Complex.normSq (u x - v (e x)) := by
  rw [← radius_reindex v e]
  exact shorter u _

end ClockNetwork.Readout
