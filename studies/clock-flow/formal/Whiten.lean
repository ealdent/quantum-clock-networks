import ClockFlow.SignalRank

/-! If a chosen vector strongly overlaps one of its first L translates,
a short filter can lower its norm while spending only those readings.
No Gram matrix inverse or frequency separation is used. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

variable {L R : ℕ} {δ ε : ℝ}

def good (U : E ≃ₗᵢ[ℝ] E) (L : ℕ) (δ : ℝ) (x : E) : Prop :=
  ∀ k : ℤ, 0 < k → k ≤ L → |inner ℝ x (tick U k x)| ≤ δ * ‖x‖^2

def trim (U : E ≃ₗᵢ[ℝ] E) (x : E) (k : ℤ) (d : ℝ) := x - d • tick U k x

theorem cut (h : ¬good U L δ x) (p : 0 ≤ δ) :
    ∃ k : ℤ, ∃ d : ℝ, 0 < k ∧ k ≤ L ∧ |d| = δ ∧
      ‖trim U x k d‖^2 ≤ ‖x‖^2 * (1-δ^2) := by
  unfold good at h
  push Not at h
  obtain ⟨k,w,s,d⟩ := h
  rcases lt_or_ge (inner ℝ x (tick U k x)) 0 with v|v
  · rw [abs_of_neg v] at d
    refine ⟨k,-δ,w,s,by rw [abs_neg,abs_of_nonneg p],?_⟩
    rw [trim,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg p,
      real_inner_smul_right,fixed_norm]
    nlinarith [mul_le_mul_of_nonneg_left d.le p]
  rw [abs_of_nonneg v] at d
  refine ⟨k,δ,w,s,abs_of_nonneg p,?_⟩
  rw [trim,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg p,
    real_inner_smul_right,fixed_norm]
  nlinarith [mul_le_mul_of_nonneg_left d.le p]

def hidden (U : E ≃ₗᵢ[ℝ] E) (x b : E) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ i : ℤ, 0 < i → i ≤ N → |inner ℝ b (tick U i x)| ≤ ε

theorem hidden.loss (h : hidden U x b (L*R+L) ε) {d : ℝ}
    (p : 0 < k) (s : k ≤ L) (u : |d| = δ) :
    |inner ℝ b x| ≤ |inner ℝ b (trim U x k d)| + δ*ε := by
  have a := h k p (by omega)
  have t := mul_le_mul_of_nonneg_left a (abs_nonneg d)
  rw [← abs_mul] at t
  rw [trim,inner_sub_right,real_inner_smul_right,← u]
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans
    (by rw [sub_sub_cancel]; exact t))

theorem hidden.next (h : hidden U x b (L*R+L) ε) {d : ℝ}
    (p : 0 < k) (s : k ≤ L) (u : |d| = δ) :
    hidden U (trim U x k d) b (L*R) ((1+δ)*ε) := by
  intro j v w
  have e : tick U j (trim U x k d) = tick U j x - d • tick U (j+k) x := by
    rw [trim,join,tick,map_sub,map_smul]
    rfl
  rw [e,inner_sub_right,real_inner_smul_right,add_mul,one_mul]
  apply (abs_sub _ _).trans
  apply add_le_add (h j v (by omega))
  rw [abs_mul,← u]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg d)
  exact h _ (add_pos v p) (by omega)

end ClockFlow.Arrow
