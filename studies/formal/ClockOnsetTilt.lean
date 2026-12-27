import Formal.ClockOnsetKernel

/-!
Subtract the real kernel from a constant envelope. The new
weights are nonnegative and have the opposite Fourier moments
to a point mass of size one in 745.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
namespace Past
variable {Λ : Finset ℝ} {A : Type} [Fintype A] (R : Rule (fun i : Λ => i.val) 1 A)

def tilt (t : ℝ) (i : A) := R.prob i * (745 - (kernel Λ t (R.time i)).re) / 744

theorem nonnegative (c : Λ.card ≤ 745) (t : ℝ) (i : A) : 0 ≤ tilt R t i := by
  have h : (Λ.card:ℝ) ≤ 745 := by exact_mod_cast c
  exact div_nonneg (mul_nonneg (R.positive i).le (sub_nonneg.mpr
    ((ceiling Λ _ _).trans h))) (by norm_num)

theorem normalized (z : 0 ∈ Λ) (t : ℝ) : ∑ i, tilt R t i = 1 := by
  have h := real_reproduce R z (by rwa [neg_zero]) t
  simp only [rotation,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    ← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_eq_one] at h
  simp only [tilt,mul_sub,← sum_div,sum_sub_distrib,← sum_mul,R.total,h]
  norm_num

theorem opposite (z : 0 ∈ Λ) {x : ℝ} (h : x ∈ Λ) (j : -x ∈ Λ)
    (p : x ≠ 0) (t : ℝ) :
    ∑ i, (tilt R t i:ℂ) * rotation x (R.time i) = -rotation x t / 744 := by
  have l := R.zero ⟨x,h⟩ ⟨0,z⟩ (fun e => p (congrArg Subtype.val e))
  simp only [sub_zero,one_mul] at l
  have m (i : A) : (tilt R t i:ℂ) * rotation x (R.time i) =
      (745 * ((R.prob i:ℂ) * rotation x (R.time i)) -
        (R.prob i:ℂ) * ((kernel Λ t (R.time i)).re:ℂ) * rotation x (R.time i)) / 744 := by
    unfold tilt
    push_cast
    ring
  simp only [m,← sum_div,sum_sub_distrib,← mul_sum,l,real_reproduce R h j,mul_zero,zero_sub]

end Past

end ClockNetwork.Onset
