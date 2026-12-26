import ClockFlow.TransportPath

/-! Angular errors add along successive segments. -/
noncomputable section
namespace ClockFlow.Transport
open Real Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b c : E}

def arc (a b : E) := arccos (inner ℝ a b)

theorem component (p : ‖a‖ = 1) (q : ‖b‖ = 1) :
    ‖a-inner ℝ a b • b‖ = sin (arc a b) := by
  have h : ‖a-inner ℝ a b • b‖^2 = 1-(inner ℝ a b)^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,p,q]
    ring
  rw [arc,sin_arccos,← h,sqrt_sq (norm_nonneg _)]

theorem arc_cos (p : ‖a‖ = 1) (q : ‖b‖ = 1) : cos (arc a b) = inner ℝ a b := by
  have h : |inner ℝ a b| ≤ 1 := by simpa [p,q] using abs_real_inner_le_norm a b
  exact cos_arccos (abs_le.mp h).1 (abs_le.mp h).2

theorem triangle (p : ‖a‖ = 1) (q : ‖b‖ = 1) (r : ‖c‖ = 1) :
    arc a c ≤ arc a b + arc b c := by
  rcases le_total π (arc a b + arc b c) with k|k
  · exact (arccos_le_pi _).trans k
  have h := (abs_le.mp (abs_real_inner_le_norm (a-inner ℝ a b • b) (c-inner ℝ c b • b))).1
  rw [component p q,component r q,inner_sub_left,real_inner_smul_left,
    inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,q,show arc c b = arc b c by rw [arc,arc,real_inner_comm],
    real_inner_comm b c] at h
  have e : cos (arc a b+arc b c) ≤ inner ℝ a c := by
    rw [cos_add,arc_cos p q,arc_cos q r]
    linarith
  exact (arccos_le_arccos e).trans_eq
    (arccos_cos (add_nonneg (arccos_nonneg _) (arccos_nonneg _)) k)

theorem steps (v : ℕ → E) (n : ℕ) (p : ∀ i, i ≤ n → ‖v i‖ = 1) :
    arc (v 0) (v n) ≤ ∑ i ∈ range n, arc (v i) (v (i+1)) := by
  induction n with
  | zero => simp [arc,real_inner_self_eq_norm_sq,p 0 le_rfl]
  | succ n ih =>
    rw [sum_range_succ]
    exact (triangle (p _ (Nat.zero_le _)) (p n (by omega)) (p _ le_rfl)).trans
      (add_le_add_right (ih fun i hi => p i (by omega)) _)

end ClockFlow.Transport
