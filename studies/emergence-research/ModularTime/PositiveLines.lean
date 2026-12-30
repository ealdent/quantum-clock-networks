import ModularTime.PositiveFrequency

noncomputable section
namespace ModularTime.Words
variable {A : Type*} [Ring A] {S : Set A} {a b : A} {m n i j : ℕ}

open Set MeasureTheory Filter
open scoped ComplexConjugate
variable {f g : ℝ → ℂ}

open Complex
variable {x : ℝ}

def osc (x t : ℝ) := exp (↑t * ↑x * I)

theorem osc_neg (x t : ℝ) : conj (osc x (-t)) = osc x t := by
  unfold osc
  rw [← exp_conj]
  congr 1
  simp

theorem atom (h : 0 < x) (c : ℝ) (p : 0 ≤ c) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Iic 0) = 0 ∧
    ∀ t, charFun μ t = c * osc x t := by
  refine ⟨ENNReal.ofReal c • Measure.dirac x,?_,?_,?_⟩
  · constructor
    rw [Measure.smul_apply,Measure.dirac_apply,indicator_of_mem (mem_univ x),
      Pi.one_apply,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.smul_apply,Measure.dirac_apply,indicator_of_notMem
        (show x ∉ Iic 0 from not_le.mpr h),smul_zero]
  intro t
  rw [charFun_apply_real,integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal p,Complex.real_smul,osc]

theorem real_atom (h : 0 < x) (c : ℝ) :
    Above (fun t => (c:ℂ)*osc x t) := by
  obtain ⟨μ,u,p,b⟩ := atom h (max c 0) (le_max_right _ _)
  obtain ⟨ν,v,q,d⟩ := atom h (max (-c) 0) (le_max_right _ _)
  have e : max c 0 - max (-c) 0 = c := by
    rcases le_total 0 c with z|z
    · rw [max_eq_left z,max_eq_right (neg_nonpos.mpr z),sub_zero]
    rw [max_eq_right z,max_eq_left (neg_nonneg.mpr z),zero_sub,neg_neg]
  exact ⟨μ,ν,u,v,p,q,fun t => by rw [b,d,← sub_mul,← ofReal_sub,e]⟩

theorem line (h : 0 < x) (z : ℂ) : High (fun t => z*osc x t) := by
  constructor
  · convert real_atom h (2*z.re) using 1
    funext t
    simp only [realPart,map_mul,osc_neg,← add_mul,Complex.add_conj]
  convert real_atom h (-(2*z.im)) using 1
  funext t
  simp only [imagPart,map_mul,osc_neg,← sub_mul,Complex.sub_conj]
  rw [mul_right_comm,mul_assoc _ I I,I_mul_I,ofReal_neg,mul_neg_one]

theorem high_sum {B : Type*} (T : Finset B) (F : B → ℝ → ℂ)
    (h : ∀ i ∈ T, High (F i)) : High (fun t => ∑ i ∈ T, F i t) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa only [zero_mul,Finset.sum_empty] using line (x := 1) one_pos 0
  | @insert i s hi ih =>
    have k := h i (Finset.mem_insert_self _ _)
    have b := ih (fun j v => h j (Finset.mem_insert_of_mem v))
    simpa only [Finset.sum_insert hi,Pi.sub_def,Pi.neg_def,sub_neg_eq_add] using k.sub b.neg
end ModularTime.Words
