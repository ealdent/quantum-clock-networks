import ModularTime.AreaCharge
import ModularTime.AreaHeating

/-! Product alternatives for the two energy-limited readers. Each
measured precision equals one. The shear change γ is small against
every allowed allocation. Its cost is measured in the original state
budget, even when the shift between labels has either sign. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Real Finset Cov
set_option maxHeartbeats 800000
variable {ι : Type*} [Fintype ι] {m T B E K : ℝ} {a h d u n b x y : ι → ℝ}

theorem pair (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 ≤ d i)
    (hn : n ∈ allowed m T B a) (hmax : IsMaxOn (signal h d u) (allowed m T B a) n)
    (hb : ∀ i, 0 < b i) (hE : ∀ i, b i*d i = E) (he : 0 ≤ E)
    (hxy : ∀ i, (y i-x i)^2 ≤ K^2*(u i)^2) (hk : K^2 * signal h d u n ≤ 1) :
    ∃ v : ι → ℝ,
      (∑ i, b i * (ref 1 (y i)).loss (ref 1 (v i))) ≤ E ∧
      ∀ z ∈ allowed m T B a, (∑ i, z i * ((v i-x i)^2/h i)) ≤
        K^2 * signal h d u n := by
  let r (i : ι) := (y i - x i) / (h i + d i*n i)
  let v (i : ι) := x i + h i*r i
  have hp (i : ι) : 0 < h i+d i*n i :=
    add_pos_of_pos_of_nonneg (hh i) (mul_nonneg (hd i) (hn.1.1.1 i))
  have hr (i : ι) : (r i)^2 ≤ K^2 * (q h d u n i)^2 := by
    unfold r q
    rw [div_pow,div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hxy i) (sq_nonneg _)
  have h1 (i : ι) : b i * (ref 1 (y i)).loss (ref 1 (v i)) ≤
      E * K^2 * (d i * (w h d u n i)^2) := by
    have eq : y i - v i = d i * n i * r i := by
      have hi := hp i
      unfold v r
      field_simp
      ring
    rw [ref_gap one_pos one_pos,eq,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,
      mul_one,div_one,← hE i]
    have hnn := hb i
    unfold w
    linarith only [mul_le_mul_of_nonneg_left (hr i)
      (show 0 ≤ b i * (d i*n i)^2 by positivity)]
  refine ⟨v, (sum_le_sum (fun i _ => h1 i)).trans ?_,fun z hz => ?_⟩
  · rw [← mul_sum,mul_assoc]
    have hh₁ : penalty h d u n ≤ signal h d u n :=
      le_trans (le_add_of_nonneg_right (sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hn.1.1.1 i) (hh i).le) (sq_nonneg _)))
        (certificate hh hd hn hmax hn)
    exact mul_le_of_le_one_right he ((mul_le_mul_of_nonneg_left hh₁ (sq_nonneg K)).trans hk)
  · have hh₂ : ∑ i, z i*h i*(q h d u n i)^2 ≤ signal h d u n :=
      le_trans (le_add_of_nonneg_left (sum_nonneg fun i _ =>
        mul_nonneg (hd i) (sq_nonneg _))) (certificate hh hd hn hmax hz)
    apply le_trans _ (mul_le_mul_of_nonneg_left hh₂ (sq_nonneg K))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have eq : (v i-x i)^2 / h i = h i * (r i)^2 := by
      have hi := hh i
      unfold v
      rw [add_sub_cancel_left,mul_pow]
      field_simp
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left (hr i)
      (mul_nonneg (show 0 ≤ z i from hz.1.1.1 i) (hh i).le)]

end ModularTime.Gowdy.Design.Charge
