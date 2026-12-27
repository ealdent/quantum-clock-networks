import Formal.ClockInterveneAuditTrade

/-! A weighted pinching inequality with an explicit positive factor. Unequal sector weights let the same stationary source cover every possible final event. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
variable [Fintype L]

def centeredGram (t : L → ℝ) (i j : L) : ℂ := (t i:ℂ) * diagOne i j - 1

theorem weighted_gram {t : L → ℝ} (h : ∀ i, 0 < t i)
    (u : ∑ i, (t i)⁻¹ = 1) : Positive (centeredGram t) := by
  let b (i k : L) := (t i:ℂ) * diagOne i k - 1
  refine ⟨L,inferInstance,fun i k => b i k * ↑(Real.sqrt ((t k)⁻¹)),?_⟩
  intro i j
  have r (k : L) : b i k * ↑(Real.sqrt ((t k)⁻¹)) *
      conj (b j k * ↑(Real.sqrt ((t k)⁻¹))) =
      (t i:ℂ) * diagOne i k * diagOne j k - diagOne i k - diagOne j k + ↑((t k)⁻¹) := by
    rw [map_mul,conj_ofReal,mul_mul_mul_comm,← ofReal_mul,
      Real.mul_self_sqrt (inv_nonneg.mpr (h k).le)]
    have a : (t k:ℂ) ≠ 0 := ofReal_ne_zero.mpr (h k).ne'
    by_cases x : i = k
    · subst i
      by_cases y : j = k
      · subst j
        simp [b,diagOne]
        field_simp
        ring
      simp [b,diagOne,y]
      field_simp
      ring
    by_cases y : j = k
    · subst j
      simp [b,diagOne,x]
      field_simp
      ring
    simp [b,diagOne,x,y]
  simp only [r,sum_add_distrib,sum_sub_distrib,← ofReal_sum,u,ofReal_one]
  simp [centeredGram,diagOne]

def majorant (a : A → L) (t : L → ℝ) (R : Table A) (i j : A) :=
  (t (a i):ℂ) * diagOne (a i) (a j) * R i j

omit [Fintype L] in
theorem still (a : A → L) (H : A → ℝ) (t : L → ℝ) (R : Table A)
    (g : ∀ i j, a i = a j → R i j ≠ 0 → H i = H j) : Invariant H (majorant a t R) := by
  intro i j h
  by_cases e : R i j = 0
  · simp [majorant,e]
  simp [majorant,diagOne,show a i ≠ a j from fun z => h (g i j z e)]

theorem more {R : Table A} (s : Positive R) (a : A → L) {t : L → ℝ}
    (h : ∀ i, 0 < t i) (u : ∑ i, (t i)⁻¹ = 1) : Positive (majorant a t R - R) := by
  have y := times_pos (lift_pos (weighted_gram h u) a) s
  convert y using 1
  funext i j
  simp [majorant,centeredGram,sub_mul]

omit [Fintype L] in
theorem factor [Fintype A] (a : A → L) (t : L → ℝ) (R : Table A) :
    (total (majorant a t R)).re = ∑ i, t (a i) * (R i i).re := by
  simp [total,majorant,diagOne,re_sum,Complex.mul_re]

end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
