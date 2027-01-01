import ModularTime.AreaDateMean

/-! The conditional difference test in step units includes both ends of each
block. Separate the transported changes from the two end contributions. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open MeasureTheory
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {v : α → ℕ → E} {p M b j d : ℝ}

theorem step_units (P : Fiber α)
    (hm : 0 < M) (hp : 0 < p) (hb : 0 ≤ b) (hj : 0 ≤ j)
    (hv : ∀ᵐ x ∂P.μ, mass n (v x) = M ∧ v x (n+1)=0)
    (hi : Integrable (fun x => difference n (v x)) P.μ)
    (ho : Integrable (travel n P v) P.μ)
    (hB : p^2*(∫ x, difference n (v x) ∂P.μ) ≤ M*(b^2+j^2))
    (hd : M*d^2 = p^2*(∫ x, travel n P v x ∂P.μ)) :
    d ≤ b+j+p*P.energy/4 := by
  have he : (∫ x, difference n (v x) ∂P.μ) ≤ M*((b+j)/p)^2 := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hB,mul_nonneg hm.le (mul_nonneg hb hj)]
  have ht := conditional_speed P hm.le (show 0 ≤ (b+j)/p by positivity) hv hi ho he
  have h0 := P.energy_nonneg
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hm
  rw [hd]
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg p)).trans_eq ?_
  field_simp

omit [NormedSpace ℂ E] in
theorem two_ends {v : ℕ → E} (h0 : v 0=0) (hf : v (n+2)=0) :
    difference (n+1) v = (∑ i ∈ range n, ‖v (i+2)-v (i+1)‖^2) +
      (‖v 1‖^2 + ‖v (n+1)‖^2) := by
  rw [difference,sum_range_succ,sum_range_succ',hf,h0,Nat.zero_add,sub_zero,
    zero_sub,norm_neg,add_assoc]

end ModularTime.Gowdy.HistoryReader.Date
