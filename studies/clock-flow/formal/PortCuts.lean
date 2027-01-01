import ClockFlow.PortAnchor

/-! Order, covariance and the rank-one steps of the readout projections. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

def side (U : E ≃ₗᵢ[ℝ] E) (a : E) (i : ℤ) := tail U (tick U (i-1) a)

theorem side_iff : x ∈ side U a i ↔
    ∀ b, (∀ k : ℤ, i ≤ k → inner ℝ b (tick U k a) = 0) → inner ℝ b x = 0 := by
  rw [side,tail_iff]
  have d (b : E) : silent U (tick U (i-1) a) b ↔
      ∀ k : ℤ, i ≤ k → inner ℝ b (tick U k a) = 0 := by
    constructor
    · intro h k r
      have e := h (k-(i-1)) (by omega)
      rwa [← join,sub_add_cancel] at e
    intro h k r
    rw [← join]
    exact h _ (by omega)
  simp only [d]

theorem point_in (p : i ≤ j) : tick U j a ∈ side U a i :=
  side_iff.mpr fun _ h => h _ p

theorem nesting (p : i ≤ j) : side U a j ≤ side U a i :=
  fun _ h => side_iff.mpr fun b u => side_iff.mp h b fun k r => u k (p.trans r)

theorem clock.strict (h : clock U a) (p : i < j) : side U a j < side U a i := by
  refine lt_of_le_not_ge (nesting p.le) fun d => ?_
  have v : tick U i a ∈ side U a j := d (point_in le_rfl)
  have t := side_iff.mp v (tick U i a)
    (fun k r => by rw [relative]; exact h.out (by omega))
  rw [translate,real_inner_self_eq_norm_sq,h.unit,one_pow] at t
  exact one_ne_zero t

theorem covariance (k : ℤ) : tick U k x ∈ side U a (k+i) ↔ x ∈ side U a i := by
  have m {n j : ℤ} {z : E} (p : z ∈ side U a n) : tick U j z ∈ side U a (j+n) := by
    apply side_iff.mpr
    intro b s
    rw [adjoint]
    apply side_iff.mp p
    intro l r
    rw [← adjoint,← join]
    exact s _ (by omega)
  refine ⟨fun p => ?_,m⟩
  simpa only [← join,neg_add_cancel,neg_add_cancel_left,origin] using m (j := -k) p

theorem clock.row (h : clock U a) (p : x ∈ side U a (i+1)) :
    inner ℝ (tick U i a) x = 0 :=
  side_iff.mp p _ fun j r => by rw [relative]; exact h.out (by omega)

theorem clock.next (h : clock U a) (p : x ∈ side U a i) :
    x-inner ℝ (tick U i a) x • tick U i a ∈ side U a (i+1) := by
  apply side_iff.mpr
  intro b s
  have v := side_iff.mp p (b-inner ℝ b (tick U i a) • tick U i a) (by
    intro k l
    rw [inner_sub_left,real_inner_smul_left]
    rcases eq_or_lt_of_le l with r|r
    · rw [r,translate,real_inner_self_eq_norm_sq,h.unit,one_pow,mul_one,sub_self]
    rw [relative,h.out (by omega),s _ (by omega),mul_zero,sub_zero])
  rw [inner_sub_left,real_inner_smul_left] at v
  rwa [inner_sub_right,real_inner_smul_right,mul_comm]

end ClockFlow.Arrow
