import ModularTime.AreaCoherence

/-! Effective counts and four distinct resource bounds. Only the
two heat bounds involve the coherent length or the field budget. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Finset Real
set_option maxHeartbeats 950000

variable {I : Type*} [Fintype I] {j z n d c : I → ℝ} {m T B R : ℝ}

theorem uncharge (hb : 0 < B) (hj : ∀ i, 0 < j i) (d c : I → ℝ)
    (hn : n ∈ allowed m T (R*B) (fee B j)) :
    let z := fun i => n i / overhead B j i
    z ∈ feasible m T ∧ (∀ i, j i*z i ≤ m*B) ∧
    (∑ i, j i*z i ≤ R*B) ∧ signal (overhead B j) d c n = value d c z := by
  intro z
  have h1 (i : I) : 1 ≤ overhead B j i := le_add_of_nonneg_right (div_nonneg (hj i).le hb.le)
  have hp (i : I) : 0 < overhead B j i := one_pos.trans_le (h1 i)
  have h2 (i : I) : z i ≤ n i := div_le_self (hn.1.1.1 i) (h1 i)
  refine ⟨⟨⟨fun i => div_nonneg (hn.1.1.1 i) (hp i).le,
    fun i => (h2 i).trans (hn.1.1.2 i)⟩,
    (sum_le_sum (fun i _ => h2 i)).trans hn.1.2⟩,fun i => ?_,?_,?_⟩
  · have hu : j i / B * z i ≤ n i :=
      le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (show 0 ≤ z i from div_nonneg (hn.1.1.1 i) (hp i).le))
        (show overhead B j i*z i ≤ n i by unfold z; rw [mul_div_cancel₀ _ (hp i).ne'])
    rw [div_mul_eq_mul_div] at hu
    exact (div_le_iff₀ hb).mp (hu.trans (hn.1.1.2 i))
  · have he (i : I) : j i*z i = fee B j i*n i := by unfold fee z; ring
    simp_rw [he]
    exact hn.2
  · unfold signal value
    apply sum_congr rfl
    intro i _
    have := hp i
    unfold z
    field_simp

theorem fill (hb : 0 < B) (hr : 0 ≤ R) (ht : R ≤ T) (hj : ∀ i, 0 < j i)
    (hz : z ∈ feasible m T) (hm : ∀ i, j i*z i ≤ m*B)
    (hf : ∑ i, j i*z i ≤ R*B) (c : I → ℝ)
    (hd : ∀ i, 0 ≤ d i*z i ∧ d i*z i ≤ 1) :
    ∃ n ∈ allowed m T (R*B) (fee B j),
      (∑ i, z i*c i^2)/3 ≤ signal (overhead B j) d c n := by
  let n (i : I) := overhead B j i*z i/2
  have hn : n ∈ allowed m T (R*B) (fee B j) := lift_counts hb hr ht hj hz hm hf
  refine ⟨n,hn,?_⟩
  rw [(uncharge hb hj d c hn).2.2.2]
  unfold value
  rw [sum_div]
  apply sum_le_sum
  intro i _
  have hp : 0 < overhead B j i := by have := hj i; unfold overhead; positivity
  dsimp only
  rw [show n i / overhead B j i = z i / 2 by unfold n; field_simp]
  have hpos : 0 < 1+d i*(z i/2) := by linarith only [(hd i).1]
  rw [le_div_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left (hd i).2 (mul_nonneg (hz.1.1 i) (sq_nonneg (c i)))]

/-- Apply to a high band, assigning zero sensitivity elsewhere.
Each term is useful independently of the other three. -/
theorem four_caps (hj : ∀ i, 0 < j i) (hz : z ∈ feasible m T)
    (hm : ∀ i, j i*z i ≤ m*B) (hf : ∑ i, j i*z i ≤ R*B) (c : I → ℝ)
    {C D : ℝ} (hc : ∀ i, c i^2 ≤ C) (hd : ∀ i, c i^2/j i ≤ D) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∑ i, z i*c i^2 ≤ min (m * ∑ i, c i^2) (min (T*C)
      (min (m*B * ∑ i, c i^2/j i) (R*B*D))) := by
  have he (i : I) : z i*c i^2 = j i*z i*(c i^2/j i) := by
    have := hj i
    field_simp
  refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
  · rw [mul_sum]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hz.1.2 i) (sq_nonneg _))
  · apply le_trans _ (mul_le_mul_of_nonneg_right hz.2 hC)
    rw [sum_mul]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hc i) (hz.1.1 i))
  · rw [mul_sum]
    simp_rw [he]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hm i)
      (div_nonneg (sq_nonneg _) (hj i).le))
  · apply le_trans _ (mul_le_mul_of_nonneg_right hf hD)
    rw [sum_mul]
    simp_rw [he]
    exact sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hd i) (mul_nonneg (hj i).le (hz.1.1 i)))

end ModularTime.Gowdy.Design.Charge
