import Formal.ClockLampOrbitScore

/-!
If the moment columns are dependent, move the probabilities
along a dependence with a sign that never loses reward. Stop
when at least one probability reaches zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {A : Type} [Fintype A] {X : Type} [AddCommGroup X] [Module ℝ X]

theorem direction (x : A → X × ℝ) (h : ¬ LinearIndependent ℝ x) (b : A → ℝ) :
    ∃ g : A → ℝ, ∑ i, g i • x i = 0 ∧ (∃ i, g i ≠ 0) ∧ ∑ i, g i * b i ≤ 0 := by
  obtain ⟨g,q,i,l⟩ := Fintype.not_linearIndependent_iff.mp h
  rcases le_total (∑ i, g i * b i) 0 with d|d
  · exact ⟨g,q,⟨i,l⟩,d⟩
  exact ⟨fun i => -g i,by simp [neg_smul,sum_neg_distrib,q],⟨i,neg_ne_zero.mpr l⟩,
    by simpa only [neg_mul,sum_neg_distrib,neg_nonpos] using d⟩

theorem descend (x : A → X × ℝ) (m : ∀ i, (x i).2 = 1) (h : ¬ LinearIndependent ℝ x)
    (b w : A → ℝ) (p : ∀ i, 0 < w i) :
    ∃ y : A → ℝ, (∀ i, 0 ≤ y i) ∧ (∃ i, y i = 0) ∧
      ∑ i, y i • x i = ∑ i, w i • x i ∧ ∑ i, w i*b i ≤ ∑ i, y i*b i := by
  obtain ⟨g,u,⟨v,o⟩,d⟩ := direction x h b
  have j := congrArg Prod.snd u
  simp only [Prod.snd_sum,Prod.smul_snd,m,smul_eq_mul,mul_one,Prod.snd_zero] at j
  obtain ⟨k,s,t⟩ := exists_pos_of_sum_zero_of_exists_nonzero g j ⟨v,mem_univ _,o⟩
  obtain ⟨i,l,a⟩ := exists_min_image (univ.filter fun i => 0 < g i) (fun i => w i / g i)
    ⟨k,mem_filter.mpr ⟨s,t⟩⟩
  have e := (mem_filter.mp l).2
  let r := w i / g i
  have q : 0 < r := div_pos (p i) e
  refine ⟨fun j => w j-r*g j,?_,⟨i,?_⟩,?_,?_⟩
  · intro y
    apply sub_nonneg.mpr
    by_cases f : 0 < g y
    · exact (le_div_iff₀ f).mp (a y (mem_filter.mpr ⟨mem_univ _,f⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos q.le (not_lt.mp f)).trans (p y).le
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ e.ne').symm
  · simp only [sub_smul,mul_smul,sum_sub_distrib,← smul_sum,u,smul_zero,sub_zero]
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  linarith only [mul_nonpos_of_nonneg_of_nonpos q.le d]

end ClockNetwork.LampOrbit
