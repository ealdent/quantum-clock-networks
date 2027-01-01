import GowdyVolumeUVProductBase

/-! # Quadratic control of the real part of complex overlap products

The complex error at each site can be linear in time. The real deficit
only sees the individual real deficits and products of two errors.
A summable envelope therefore gives a uniform quadratic tail estimate.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVProduct
open Filter
set_option maxHeartbeats 780000

theorem prod_deviation {ι : Type*} (s : Finset ι) (z : ι → ℂ) (w : ι → ℝ) (r : ℝ)
    (hn : ∀ i ∈ s, ‖z i‖ ≤ 1) (h₁ : ∀ i ∈ s, ‖z i - 1‖ ≤ w i * |r|) :
    ‖(∏ i ∈ s, z i) - 1‖ ≤ (∑ i ∈ s, w i) * |r| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp := Finset.mem_insert_self i s
    have ht := Finset.subset_insert i s
    rw [Finset.prod_insert hi,Finset.sum_insert hi,add_mul,
      show z i * (∏ j ∈ s, z j) - 1 = z i - 1 + z i * ((∏ j ∈ s, z j) - 1) by ring]
    refine (norm_add_le _ _).trans (add_le_add (h₁ i hp) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hn i hp)).trans
      (ih (fun j hj => hn j (ht hj)) (fun j hj => h₁ j (ht hj)))

private theorem deficit_pair (a b : ℂ) :
    1 - (a*b).re ≤ 1 - a.re + (1 - b.re) + ‖a-1‖ * ‖b-1‖ := by
  have h := Complex.re_le_norm (-((a-1)*(b-1)))
  rw [Complex.neg_re,norm_neg,norm_mul] at h
  rw [show a*b = a+b-1+(a-1)*(b-1) by ring,
    Complex.add_re,Complex.sub_re,Complex.add_re,Complex.one_re]
  linarith only [h]

theorem prod_deficit {ι : Type*} (s : Finset ι) (z : ι → ℂ) (w : ι → ℝ) (r : ℝ)
    (hn : ∀ i ∈ s, ‖z i‖ ≤ 1) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h₁ : ∀ i ∈ s, ‖z i - 1‖ ≤ w i * |r|) (h₂ : ∀ i ∈ s, 1 - (z i).re ≤ w i * |r|^2) :
    1 - (∏ i ∈ s, z i).re ≤ ((∑ i ∈ s, w i) + (∑ i ∈ s, w i)^2) * |r|^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp := Finset.mem_insert_self i s
    have ht := Finset.subset_insert i s
    have hn' := fun j (hj : j ∈ s) => hn j (ht hj)
    have hw' := fun j (hj : j ∈ s) => hw j (ht hj)
    have h₁' := fun j (hj : j ∈ s) => h₁ j (ht hj)
    have hs := ih hn' hw' h₁' (fun j hj => h₂ j (ht hj))
    have he := prod_deviation s z w r hn' h₁'
    have hi' := hw i hp
    let S := ∑ j ∈ s, w j
    have hS : 0 ≤ S := Finset.sum_nonneg hw'
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    refine (deficit_pair _ _).trans ((add_le_add (add_le_add (h₂ i hp) hs)
      (mul_le_mul (h₁ i hp) he (norm_nonneg _) (by positivity))).trans ?_)
    calc
      _ = (w i + (S + S^2) + w i*S) * |r|^2 := by unfold S; ring
      _ ≤ (w i + S + (w i + S)^2) * |r|^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [mul_nonneg hi' hS,sq_nonneg (w i)]

theorem prod_small {w : ℕ → ℝ} (hs : Summable w) (hw : ∀ i, 0 ≤ w i)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M ≥ N, ∀ (z : ℕ → ℂ) (r : ℝ),
      (∀ i ∈ Finset.Ico N M, ‖z i‖ ≤ 1) →
      (∀ i ∈ Finset.Ico N M, ‖z i - 1‖ ≤ w i * |r|) →
      (∀ i ∈ Finset.Ico N M, 1 - (z i).re ≤ w i * |r|^2) →
      2*(1 - (∏ i ∈ Finset.Ico N M, z i).re) ≤ (ε * |r|)^2 := by
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq
    (min 1 (ε^2/4)) (by positivity)
  filter_upwards [eventually_ge_atTop n] with N hN
  intro M hM z r h₀ h₁ h₂
  have ht := hn M (hN.trans hM) N hN
  rw [Real.dist_eq,← Finset.sum_Ico_eq_sub _ hM] at ht
  have hu := lt_min_iff.mp ((le_abs_self _).trans_lt ht)
  have hp : 0 ≤ ∑ i ∈ Finset.Ico N M, w i := Finset.sum_nonneg fun i _ => hw i
  refine (mul_le_mul_of_nonneg_left
    (prod_deficit _ z w r h₀ (fun i _ => hw i) h₁ h₂) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [mul_le_of_le_one_right hp hu.1.le,hu.2]

#print axioms prod_deviation
#print axioms prod_deficit
#print axioms prod_small

end ADM.Gowdy.VolumeUVProduct
