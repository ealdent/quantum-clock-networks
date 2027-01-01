import SliceLinearLeakBase

/-! # Linear overlap estimates for finite measurements -/
noncomputable section
namespace ADM.Slice.Accuracy.Device
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] (D : Device ι) {δ : ℝ}

private theorem sum_op (S : Finset ι) (f : ι → Op D.H)
    (h : ∀ k ∈ S, ‖f k‖ ≤ δ) :
    ‖∑ k ∈ S, f k‖ ≤ (S.card : ℝ) * δ := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum h

/-- Two sums omit one outcome each. The compensating sum omits both.
All three have distinct adjacent outcomes, including the two repeated
outer indices in each of the first two sums. -/
theorem linear_leak_count (hd : 0 ≤ δ)
    (h : ∀ i j, i ≠ j → ‖D.effect i * D.effect j * D.effect i‖ ≤ δ)
    (i j : ι) (hne : i ≠ j) :
    ‖D.effect i * D.effect j‖ ≤ (3 * (Fintype.card ι : ℝ) - 4) * δ := by
  classical
  let S := Finset.univ.erase i
  let T := Finset.univ.erase j
  let V := S.erase j
  have hj : j ∈ S := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩
  have hs : (S.card:ℝ) + 1 = (Fintype.card ι : ℝ) := by
    exact_mod_cast (Finset.card_erase_add_one (Finset.mem_univ i))
  have ht : (T.card:ℝ) + 1 = (Fintype.card ι : ℝ) := by
    exact_mod_cast (Finset.card_erase_add_one (Finset.mem_univ j))
  have hv : (V.card:ℝ) + 1 = (S.card:ℝ) := by
    exact_mod_cast (Finset.card_erase_add_one hj)
  have mixed (a b c : ι) (hab : a ≠ b) (hcb : c ≠ b) :
      ‖D.effect a * D.effect b * D.effect c‖ ≤ δ :=
    D.mixed_le hd a b c (h a b hab) (h c b hcb)
  have h₁ := D.sum_op S (fun k => D.effect k * D.effect i * D.effect j)
    (fun k hk => mixed k i j (Finset.mem_erase.mp hk).1 hne.symm)
  have h₂ := D.sum_op T (fun k => D.effect i * D.effect j * D.effect k)
    (fun k hk => mixed i j k hne (Finset.mem_erase.mp hk).1)
  have h₃ := D.sum_op V (fun k => D.effect i * D.effect k * D.effect j)
    (fun k hk => mixed i k j
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm (Finset.mem_erase.mp hk).1.symm)
  have hS : ∑ k ∈ S, D.effect k = 1 - D.effect i := by
    rw [eq_sub_iff_add_eq,Finset.sum_erase_add _ _ (Finset.mem_univ i),D.total]
  have hT : ∑ k ∈ T, D.effect k = 1 - D.effect j := by
    rw [eq_sub_iff_add_eq,Finset.sum_erase_add _ _ (Finset.mem_univ j),D.total]
  have hV : ∑ k ∈ V, D.effect k = 1 - D.effect i - D.effect j := by
    rw [eq_sub_iff_add_eq,Finset.sum_erase_add _ _ hj,hS]
  rw [← Finset.sum_mul,← Finset.sum_mul,hS] at h₁
  rw [← Finset.mul_sum,hT] at h₂
  rw [← Finset.sum_mul,← Finset.mul_sum,hV] at h₃
  have he : (1-D.effect i) * D.effect i * D.effect j +
      D.effect i * D.effect j * (1-D.effect j) -
      D.effect i * (1-D.effect i-D.effect j) * D.effect j = D.effect i * D.effect j := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,mul_assoc]
    abel
  have hn := (norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
  rw [he] at hn
  refine hn.trans_eq ?_
  rw [show (S.card:ℝ) = (Fintype.card ι : ℝ)-1 by linarith only [hs],
      show (T.card:ℝ) = (Fintype.card ι : ℝ)-1 by linarith only [ht],
      show (V.card:ℝ) = (Fintype.card ι : ℝ)-2 by linarith only [hv,hs]]
  ring

theorem linear_leak (hd : 0 ≤ δ)
    (h : ∀ i j, i ≠ j → ‖D.effect i * D.effect j * D.effect i‖ ≤ δ)
    (i j : ι) (hne : i ≠ j) :
    ‖D.effect i * D.effect j‖ ≤ 3 * (Fintype.card ι : ℝ) * δ :=
  (D.linear_leak_count hd h i j hne).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) hd)

theorem linear_leak_of_prob (hd : 0 ≤ δ)
    (h : ∀ i j, i ≠ j → ∀ x,
      (⟪x,(D.effect i * D.effect j * D.effect i) x⟫_ℂ).re ≤ δ * ‖x‖^2)
    (i j : ι) (hne : i ≠ j) :
    ‖D.effect i * D.effect j‖ ≤ 3 * (Fintype.card ι : ℝ) * δ :=
  D.linear_leak hd (fun a b hab => D.compressed_norm hd a b (h a b hab)) i j hne

/-- It is enough to test the stated probabilities on normalized inputs. -/
theorem linear_leak_of_unit (hd : 0 ≤ δ)
    (h : ∀ i j, i ≠ j → ∀ x, ‖x‖ = 1 →
      (⟪x,(D.effect i * D.effect j * D.effect i) x⟫_ℂ).re ≤ δ)
    (i j : ι) (hne : i ≠ j) :
    ‖D.effect i * D.effect j‖ ≤ (3 * (Fintype.card ι : ℝ) - 4) * δ :=
  D.linear_leak_count hd (fun a b hab => D.mixed_of_unit hd a b a (h a b hab) (h a b hab))
    i j hne

#print axioms linear_leak_count
#print axioms linear_leak
#print axioms linear_leak_of_prob
#print axioms linear_leak_of_unit
end ADM.Slice.Accuracy.Device
