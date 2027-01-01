import ClockFlow.Noise

/-! A sharp nominal threshold with a conservative calibration allowance.
This certifies the order of the rounded signs, not an exact ideal kernel. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset Complex
variable {P : Type*} [Fintype P] {r : P → ℝ} {S : Matrix P P ℝ}
    {E : Matrix P P ℂ} {x : P → ℂ} {τ ε η : ℝ}

theorem rounding_slack (s : Census.Signs S) (h : Safe r) (v : Disturbed r S E x)
    (he : ∀ i j, ‖E i j‖ ≤ η) (t : 1 < τ) (budget : Safe fun i => τ*r i)
    (pe : 0 ≤ ε) (allow : τ*(η*∑ i, r i) ≤ ε*(τ-1)) :
    (1-ε)*cost r S x ≤ reading r x := by
  have pm : 0 ≤ mass r x := sum_nonneg fun i _ => mul_nonneg (h.positive i).le (sq_pos _)
  have bound := mul_le_mul_of_nonneg_left (cost_floor s budget t x) pe
  have err := mul_le_mul_of_nonneg_right allow pm
  have pt : 0 < τ := by linarith
  have a := mul_le_mul_of_nonneg_left (error_mass h v he) pt.le
  apply le_of_mul_le_mul_left _ pt
  linarith

theorem scale_reading (x : P → ℂ) (r : P → ℝ) (a : ℝ) :
    reading r ((a:ℂ) • x) = a * reading r x := by
  simp [reading,mul_sum,mul_left_comm]

theorem rounded_score (s : Census.Signs S) (h : Safe r) (v : Disturbed r S E x)
    (he : ∀ i j, ‖E i j‖ ≤ η) (t : 1 < τ) (budget : Safe fun i => τ*r i)
    (pe : 0 ≤ ε) (small : ε < 1) (allow : τ*(η*∑ i, r i) ≤ ε*(τ-1))
    {y} (q : Responds r S y) : (1-ε)*reading r x ≤ reading r y := by
  have a := mul_le_mul_of_nonneg_left (rounding_slack s h v he t budget pe allow)
    (sub_nonneg.mpr small.le)
  have b := best_vector h s q (((1-ε : ℝ) : ℂ) • x)
  rw [split_profit, scale_reading, scale_cost,
    show sq (((1-ε : ℝ) : ℂ)) = (1-ε)^2 by simp [sq]] at b
  linarith

theorem robust_order (h : Budget r) (s : Census.Signs S) (v : Disturbed r S E x)
    (he : ∀ i j, ‖E i j‖ ≤ η) (t : 1 < τ) (budget : Budget fun i => τ*r i)
    (pe : 0 ≤ ε) (small : ε < 1) (allow : τ*(η*∑ i, r i) ≤ ε*(τ-1))
    {a b c} (f : Floors r a b c) {q : ℝ} (lower : q ≤ reading r x)
    (gt : ceiling (angle r univ) a b c < (1-ε)*q) {d : ℂ} (nd : d ≠ 0) :
    ∃ l, Line (Matrix.of fun i j => (S i j : ℂ)*d) d l := by
  classical
  obtain ⟨y,hy⟩ := (solvable h.safe s).exists
  have a₁ := rounded_score s h.safe v he t budget.safe pe small allow hy
  have a₂ := mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr small.le)
  have lt := gt.trans_le (a₂.trans a₁)
  apply Census.line_of_bulk s nd
  apply (Census.exact_iff s).mpr
  exact fun i j k p q g => lt.not_ge (triangle_ceiling h s hy ⟨i,j,k,p,q,g⟩ f)

end ClockFlow.Envelope
