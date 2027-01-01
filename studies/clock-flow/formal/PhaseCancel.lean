import ClockFlow.ActiveReader
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A phase-only implementation realizes every balanced finite spectrum. -/
noncomputable section
namespace ClockFlow.Reader
open Real Finset
variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {p : ℝ}

theorem balance (hp : 0 ≤ p) (h : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ p) :
    ∃ f : ι → Bool, |∑ i ∈ s, (if f i then w i else -w i)| ≤ p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => false,by simpa⟩
  | @insert i s hi ih =>
    obtain ⟨f,r⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    let u := ∑ j ∈ s, (if f j then w j else -w j)
    obtain ⟨l,k⟩ := abs_le.mp (show |u| ≤ p from r)
    obtain ⟨a,b⟩ := h i (mem_insert_self _ _)
    let g := Function.update f i (decide (u ≤ 0))
    refine ⟨g,?_⟩
    have e : (∑ j ∈ s, (if g j then w j else -w j)) = u := by
      apply sum_congr rfl
      intro j hj
      simp [g,Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [sum_insert hi,e,abs_le]
    simp only [g,Function.update_self,decide_eq_true_eq]
    split <;> constructor <;> linarith

def pulse (f : ι → Bool) (i : ι) (t : ℝ) : ℂ :=
  if f i then 1 else Complex.exp ((π-t)*Complex.I)

theorem cancel (hp : 0 < p) (h : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ p)
    (m : p ≤ ∑ i ∈ s, w i) :
    ∃ z : ι → ℂ, ∃ u : ℂ, (∀ i, ‖z i‖ = 1) ∧ ‖u‖ = 1 ∧
      p*u + ∑ i ∈ s, w i*z i = 0 := by
  obtain ⟨f,r⟩ := balance hp.le h
  let F (t : ℝ) := ∑ i ∈ s, (w i:ℂ)*pulse f i t
  have a : ‖F 0‖ ≤ p := by
    have e : F 0 = ((∑ i ∈ s, if f i then w i else -w i : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun i _ => ?_
      cases g : f i <;> simp [pulse,g,Complex.exp_pi_mul_I]
    rwa [e,Complex.norm_real,Real.norm_eq_abs]
  have b : p ≤ ‖F π‖ := by
    have e : F π = ((∑ i ∈ s, w i : ℝ) : ℂ) := by simp [F,pulse]
    rw [e,Complex.norm_real,Real.norm_eq_abs]
    exact m.trans (le_abs_self _)
  have d : Continuous (fun t => ‖F t‖) := by
    refine Continuous.norm (continuous_finset_sum s fun i _ => ?_)
    cases g : f i <;> simp [pulse,g] <;> fun_prop
  obtain ⟨t,_,u⟩ := intermediate_value_Icc pi_pos.le d.continuousOn ⟨a,b⟩
  change ‖F t‖ = p at u
  refine ⟨fun i => pulse f i t,-F t/p,fun i => ?_,?_,?_⟩
  · cases g : f i <;> simp [pulse,g,Complex.norm_exp]
  · rw [norm_div,norm_neg,u,Complex.norm_real,norm_eq_abs,abs_of_pos hp,div_self hp.ne']
  change (p:ℂ)*(-F t/p)+F t=0
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),neg_add_cancel]

end ClockFlow.Reader
