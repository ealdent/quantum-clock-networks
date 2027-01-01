import ModularTime.AreaOrbitAverage

/-! Independent initial squeezes for the time-averaged lower bound.
a is the square root of the occupation weight, d the size of the
per-mode derivative. The scale allocation minimizes the sum of the
squared shift-to-width ratios for this class of priors. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset
set_option maxHeartbeats 1250000
variable {ι : Type*} {s : Finset ι} {a d v : ι → ℝ} {E : ℝ}

def span (s : Finset ι) (a d : ι → ℝ) := ∑ i ∈ s, a i*d i
def blur (s : Finset ι) (E : ℝ) (a d : ι → ℝ) (i : ι) :=
  E*d i/(a i*span s a d)

theorem best_scale (hv : ∀ i ∈ s, 0 < v i)
    (hb : ∑ i ∈ s, a i^2 * v i ≤ E) :
    span s a d ^ 2 ≤ E * ∑ i ∈ s, d i^2/v i := by
  let f := fun i => a i * √(v i)
  let g := fun i => d i / √(v i)
  have he : span s a d = ∑ i ∈ s, f i*g i := by
    refine sum_congr rfl fun i hi => ?_
    have := sqrt_pos.mpr (hv i hi)
    unfold f g
    field_simp
  have hf : ∑ i ∈ s, f i^2 = ∑ i ∈ s, a i^2 * v i :=
    sum_congr rfl fun i hi => by unfold f; rw [mul_pow,sq_sqrt (hv i hi).le]
  have hg : ∑ i ∈ s, g i^2 = ∑ i ∈ s, d i^2/v i :=
    sum_congr rfl fun i hi => by unfold g; rw [div_pow,sq_sqrt (hv i hi).le]
  rw [he,← hg]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right
    (hf.le.trans hb) (sum_nonneg fun _ _ => sq_nonneg _))

theorem attain_scale (ha : ∀ i ∈ s, 0 < a i) (hd : ∀ i ∈ s, 0 < d i)
    (hs : s.Nonempty) (hE : 0 < E) :
    0 < span s a d ∧ (∀ i ∈ s, 0 < blur s E a d i) ∧
      (∑ i ∈ s, a i^2*blur s E a d i) = E ∧
      (∑ i ∈ s, d i^2/blur s E a d i) = span s a d ^ 2/E := by
  have h := sum_pos (s:=s) (f:=fun i => a i*d i)
    (fun i hi => mul_pos (ha i hi) (hd i hi)) hs
  change 0 < span s a d at h
  refine ⟨h,fun i hi => div_pos (mul_pos hE (hd i hi)) (mul_pos (ha i hi) h),?_,?_⟩
  · calc
      _ = (E/span s a d)*span s a d := by
        conv => rhs; arg 2; unfold span
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have := ha i hi
        unfold blur
        field_simp
      _ = E := div_mul_cancel₀ _ h.ne'
  calc
    _ = (span s a d/E)*span s a d := by
      conv => rhs; arg 2; unfold span
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have := hd i hi
      unfold blur
      field_simp
    _ = _ := by ring

theorem affinity_product {b : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ b i) (hu : ∀ i ∈ s, b i ≤ 1) :
    1-∏ i ∈ s, b i ≤ ∑ i ∈ s, (1-b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := ih (fun j hj => hp j (mem_insert_of_mem hj))
      (fun j hj => hu j (mem_insert_of_mem hj))
    have ht := prod_le_one (s:=s) (f:=b) (fun j hj => hp j (mem_insert_of_mem hj))
      (fun j hj => hu j (mem_insert_of_mem hj))
    rw [prod_insert hi,sum_insert hi]
    linarith only [hs,mul_nonneg (sub_nonneg.mpr ht)
      (sub_nonneg.mpr (hu i (mem_insert_self i s)))]

end ModularTime.Gowdy.Typical
