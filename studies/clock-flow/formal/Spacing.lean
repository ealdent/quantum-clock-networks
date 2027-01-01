import ClockFlow.Grid

/-! Equal spacing minimizes the worst phase error. The tangent
identity also quantifies the cost of a nonuniform schedule. -/
noncomputable section
namespace ClockFlow.Transport
open Real Finset
variable {x a : ℝ}

theorem bend_nonneg (x : ℝ) : 0 ≤ bend x := by
  unfold bend
  exact sub_nonneg.mpr (sqrt_le_iff.mpr ⟨pi_pos.le,by linarith [sq_nonneg x]⟩)

theorem bend_full (h : π ≤ x) : bend x = π := by
  unfold bend
  rw [sqrt_eq_zero_of_nonpos (by nlinarith [pi_pos] : π^2-x^2 ≤ 0),sub_zero]

theorem tangent (p : 0 ≤ a) (h : a ≤ π) (q : 0 ≤ x) (l : x ≤ π) :
    2*(π-bend a)*(bend x-bend a) =
      2*a*(x-a)+(x-a)^2+(bend x-bend a)^2 := by
  unfold bend
  have w := sq_sqrt (show 0 ≤ π^2-a^2 by nlinarith)
  have z := sq_sqrt (show 0 ≤ π^2-x^2 by nlinarith)
  linarith

variable {ι : Type*} {s : Finset ι} {f : ι → ℝ}

def cost (s : Finset ι) (f : ι → ℝ) := min π (∑ i ∈ s, bend (f i))

theorem saturated (h : ∃ i ∈ s, π ≤ f i) : cost s f = π := by
  obtain ⟨i,hi,l⟩ := h
  have k := single_le_sum (f := fun j => bend (f j)) (fun j _ => bend_nonneg _) hi
  dsimp only at k
  rw [bend_full l] at k
  exact min_eq_left k

theorem spacing_price (h : 0 ≤ a) (p : a ≤ π) (q : ∀ i ∈ s, 0 ≤ f i)
    (k : ∀ i ∈ s, f i ≤ π) (t : ∑ i ∈ s, f i = s.card*a) :
    2*(π-bend a)*((∑ i ∈ s, bend (f i))-s.card*bend a) =
      (∑ i ∈ s, (f i-a)^2)+∑ i ∈ s, (bend (f i)-bend a)^2 := by
  have z := sum_congr (s₁ := s) rfl fun i hi => tangent h p (q i hi) (k i hi)
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,
    sum_const,nsmul_eq_mul,t,sub_self,mul_zero,zero_add] at z
  exact z

theorem spacing (w : 0 < s.card) (q : ∀ i ∈ s, 0 ≤ f i)
    (t : ∑ i ∈ s, f i = s.card*a) :
    min π (s.card * bend a) ≤ cost s f := by
  by_cases h : ∃ i ∈ s, π ≤ f i
  · rw [saturated h]; exact min_le_left _ _
  push Not at h
  have u : (0:ℝ) < s.card := by exact_mod_cast w
  have e : 0 ≤ a := nonneg_of_mul_nonneg_right
    (t ▸ (sum_nonneg q : 0 ≤ ∑ i ∈ s, f i)) u
  have r : a < π := by
    apply lt_of_mul_lt_mul_left _ u.le
    rw [← t,← nsmul_eq_mul,← sum_const]
    exact sum_lt_sum_of_nonempty (card_pos.mp w) h
  have l : 0 < 2*(π-bend a) := by
    rw [bend,sub_sub_cancel]
    exact mul_pos (by norm_num) (sqrt_pos.mpr (by nlinarith))
  have b := spacing_price e r.le q (fun i hi => (h i hi).le) t
  apply min_le_min le_rfl
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ l
  rw [b]
  exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

end ClockFlow.Transport
