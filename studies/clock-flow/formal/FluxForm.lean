import ClockFlow.FluxContrast
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Ring

/-! Currents in a simultaneous eigenbasis. Gradient coefficients
are invisible on orthogonal outcomes of arbitrary rank. -/
noncomputable section
namespace ClockFlow.Flux
open scoped ComplexConjugate
open Finset Matrix

abbrev Obs (I : Type*) := Matrix I I ℂ
abbrev Edge (I : Type*) := I → I → ℝ
variable {I : Type*}

def area (p E : I → ℝ) : Edge I := fun i j => p i * E j - p j * E i
def curl (A : Edge I) (i j k : I) := A i j + A j k + A k i
def Skew (A : Edge I) := ∀ i j, A j i = -A i j
def Flat (A : Edge I) := ∀ i j k, curl A i j k = 0
def gradient (g : I → ℝ) : Edge I := fun i j => g i - g j

theorem area_skew (p E : I → ℝ) : Skew (area p E) := by
  intro i j
  simp [area]

theorem skew_diag {A : Edge I} (h : Skew A) (i : I) : A i i = 0 := by
  linarith [h i i]

theorem primitive [Nonempty I] {A : Edge I} (h : Skew A) :
    Flat A ↔ ∃ g, A = gradient g := by
  obtain ⟨k⟩ := ‹Nonempty I›
  constructor
  · intro z
    refine ⟨fun i => A i k, ?_⟩
    funext i j
    unfold gradient
    have t := z i j k
    unfold curl at t
    linarith only [t,h i k]
  rintro ⟨g,rfl⟩ i j k
  unfold curl gradient
  ring

variable [Fintype I]

def weight (p : I → ℝ) (P : Obs I) := ∑ i, p i * (P i i).re
def angle (P Q : Obs I) (i j : I) := (P i j * Q j i).im
def flux (A : Edge I) (P Q : Obs I) := ∑ i, ∑ j, A i j * angle P Q i j

omit [Fintype I] in
theorem reverse {P Q : Obs I} (h : P.IsHermitian) (k : Q.IsHermitian) (i j : I) :
    angle P Q j i = -angle P Q i j := by
  change (P j i * Q i j).im = _
  rw [show P j i = conj (P i j) from (h.apply j i).symm,
    show Q i j = conj (Q j i) from (k.apply i j).symm,← map_mul]
  exact Complex.conj_im _

theorem skew_flux {A : Edge I} (h : Skew A) (P Q : Obs I) :
    flux A Q P = -flux A P Q := by
  unfold flux
  rw [sum_comm,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [h i j,neg_mul,angle,angle,mul_comm (Q j i)]

theorem flat_silent [Nonempty I] {A : Edge I} (h : Skew A) (z : Flat A)
    {P Q : Obs I} (l : P.IsHermitian) (k : Q.IsHermitian) (o : P*Q=0) :
    flux A P Q = 0 := by
  obtain ⟨g,rfl⟩ := (primitive h).mp z
  have row (i : I) : ∑ j, angle P Q i j = 0 := by
    rw [show (∑ j, angle P Q i j) = ((P*Q) i i).im by
      simp [angle,Matrix.mul_apply,Complex.im_sum],o]
    simp
  have col (i : I) : ∑ j, angle P Q j i = 0 := by
    simp_rw [fun j => reverse l k i j]
    rw [sum_neg_distrib,row,neg_zero]
  unfold flux gradient
  simp only [sub_mul,sum_sub_distrib,← mul_sum,row,mul_zero,zero_sub]
  rw [sum_neg_distrib,sum_comm]
  simp only [← mul_sum,col,mul_zero,sum_const_zero,neg_zero]

theorem expectation (p : I → ℝ) (P : Obs I) [DecidableEq I] :
    weight p P = (trace (P * diagonal (fun i => (p i : ℂ)))).re := by
  simp [weight,trace,Complex.re_sum,mul_diagonal,mul_comm]

theorem trace_formula [DecidableEq I] (p E : I → ℝ)
    {P Q : Obs I} (h : P.IsHermitian) (k : Q.IsHermitian) :
    flux (area p E) P Q =
      2*(trace (P * diagonal (fun j => (E j : ℂ)) * Q *
        diagonal (fun i => (p i : ℂ)))).im := by
  let f : I → I → ℝ := fun i j => p i * E j * angle P Q i j
  have t : (trace (P * diagonal (fun j => (E j : ℂ)) * Q *
        diagonal (fun i => (p i : ℂ)))).im = ∑ i, ∑ j, f i j := by
    simp only [trace,diag_apply,mul_diagonal,Complex.im_sum]
    apply sum_congr rfl
    intro i _
    rw [Matrix.mul_apply,sum_mul,Complex.im_sum]
    simp only [mul_diagonal]
    apply sum_congr rfl
    intro j _
    simp [f,angle,Complex.mul_im,Complex.mul_re]
    ring
  rw [t,two_mul,show (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f i j =
      ∑ i, ∑ j, (f i j + f j i) by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => f j i)]]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [f,area,reverse h k i j]
  ring

def observe (Φ : Obs I →ₗ[ℝ] Obs I) : Response (Obs I) :=
  LinearMap.mk₂ ℝ (fun P Q => (trace (Φ P * Q)).re)
    (by intros; simp [add_mul]) (by intros; simp [smul_mul_assoc,Complex.real_smul])
    (by intros; simp [mul_add]) (by intros; simp [mul_smul_comm,Complex.real_smul])

end ClockFlow.Flux
