import Formal.ClockOnsetAncient

/-!
Recover a phase at a selected time by a weighted sum over
any earlier orthogonality rule. The kernel costs at most one
unit of magnitude per distinct frequency.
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

def kernel (Λ : Finset ℝ) (t s : ℝ) : ℂ :=
  ∑ y : Λ, rotation y.val t * conj (rotation y.val s)

theorem ceiling (Λ : Finset ℝ) (t s : ℝ) :
    (kernel Λ t s).re ≤ (Λ.card:ℝ) := by
  apply (Complex.re_le_norm _).trans
  unfold kernel
  apply (norm_sum_le _ _).trans
  simp [Density.mod_one]

theorem reproduce (x : Λ) (t : ℝ) :
    ∑ i, (R.prob i:ℂ) * kernel Λ t (R.time i) * rotation x.val (R.time i) =
      rotation x.val t := by
  unfold kernel
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  have h (y : Λ) (i : A) :
      (R.prob i:ℂ) * (rotation y.val t * conj (rotation y.val (R.time i))) *
          rotation x.val (R.time i) =
        rotation y.val t * ((R.prob i:ℂ) *
          (rotation x.val (R.time i) * conj (rotation y.val (R.time i)))) := by ring
  simp only [h,← mul_sum,integral R]
  simp

theorem real_reproduce {x : ℝ} (h : x ∈ Λ) (j : -x ∈ Λ) (t : ℝ) :
    ∑ i, (R.prob i:ℂ) * ((kernel Λ t (R.time i)).re:ℂ) * rotation x (R.time i) =
      rotation x t := by
  have p := reproduce R ⟨x,h⟩ t
  have q := congrArg (conj : ℂ → ℂ) (reproduce R ⟨-x,j⟩ t)
  simp only [map_sum,map_mul,Complex.conj_ofReal,flip_time,neg_neg] at q
  change ∑ i, (R.prob i:ℂ) * kernel Λ t (R.time i) * rotation x (R.time i) =
    rotation x t at p
  apply (mul_right_cancel₀ (two_ne_zero (α:=ℂ)))
  rw [sum_mul,mul_two]
  conv_rhs => lhs; rw [← p]
  conv_rhs => rhs; rw [← q]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [Complex.re_eq_add_conj]; ring

end Past

end ClockNetwork.Onset
