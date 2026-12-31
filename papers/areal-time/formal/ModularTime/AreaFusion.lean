import ModularTime.AreaConverse

/-! A single physical pair must be hard even for a reader that may combine
the two signals. Bound the optimized joint resolution by two separate
design certificates, then construct the pair for their mean. -/
noncomputable section
namespace ModularTime.Gowdy.Design
open Real Set Finset
set_option maxHeartbeats 1000000

theorem cancel_scale {r s C ε t : ℝ} (hr : 1 ≤ r) (hs : r ≤ s)
    (hC : 1 ≤ C) (he : 0 ≤ ε) (hgap : C*(s-r) ≤ t) :
    ∃ g ∈ Icc 1 (1+ε), r ≤ s/g ∧ s/g ≤ s ∧ C*(s/g-r) ≤ max (t-ε) 0 := by
  have hr' := zero_lt_one.trans_le hr
  have hs' := hr'.trans_le hs
  rcases le_total (s/r) (1+ε) with h|h
  · refine ⟨s/r,⟨(one_le_div hr').mpr hs,h⟩,?_⟩
    rw [show s/(s/r) = r by field_simp]
    exact ⟨le_rfl,hs,by rw [sub_self,mul_zero]; exact le_max_right _ _⟩
  · have hg : 0 < 1+ε := by positivity
    have hg1 : 1 ≤ 1+ε := by linarith
    have ham : r ≤ s/(1+ε) := (le_div_iff₀ hg).mpr (by
      rw [mul_comm];exact (le_div_iff₀ hr').mp h)
    refine ⟨1+ε,⟨hg1,le_rfl⟩,ham,div_le_self hs'.le hg1,?_⟩
    refine le_trans ?_ (le_max_left _ _)
    have hprod := mul_le_mul_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le hC (hr.trans ham)) he
    have hid : C*(s/(1+ε)-r)+ C*(s/(1+ε))*ε = C*(s-r) := by field_simp;ring
    linarith

theorem merge_gap {r s a b u v : ℝ} (hrs : r ≤ s) (hs : 0 ≤ s)
    (hu : 16*(1+|a|)*(s-r) ≤ u) (hv : 16*s*|b-a| ≤ v) :
    (s-r)^2+(-s*b - -r*a)^2 ≤ ((u+v)/2)^2/64 := by
  have h : |(-s*b) - -r*a| ≤ s*|b-a|+(s-r)*|a| := by
    rw [show -s*b - -r*a = -(s*(b-a)+(s-r)*a) by ring,abs_neg]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg (sub_nonneg.mpr hrs)]
  have hp : 0 ≤ s-r := sub_nonneg.mpr hrs
  have hb : (s-r)+|(-s*b) - -r*a| ≤ (u+v)/16 := by linarith only [h,hu,hv]
  have he := pow_le_pow_left₀ (add_nonneg hp (abs_nonneg _)) hb 2
  rw [add_sq,sq_abs] at he
  linarith only [he,mul_nonneg hp (abs_nonneg (-s*b - -r*a))]

variable {ι : Type*} [Fintype ι] {u v d n : ι → ℝ} {m T E : ℝ}
def meanSignal (u v : ι → ℝ) (i : ι) := (u i+v i)/2

theorem merged_value (hd : ∀ i, 0 ≤ d i) (hn : n ∈ feasible m T)
    (hu : value d u n ≤ 1) (hv : value d v n ≤ 1) :
    value d (meanSignal u v) n ≤ 1 := by
  have hm : 2*value d (meanSignal u v) n ≤ value d u n + value d v n := by
    unfold value meanSignal
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hn0 : 0 ≤ n i := hn.1.1 i
    have h := hd i
    rw [← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_nonneg hn0 (sq_nonneg (u i-v i))]
  linarith

theorem combined_pair {r s a b w : ι → ℝ}
    (hm : 0 ≤ m) (hT : 0 ≤ T) (hE0 : 0 ≤ E)
    (hd : ∀ i, 0 ≤ d i) (hw : ∀ i, 0 < w i) (hE : ∀ i, w i*d i = E)
    (hr : ∀ i, 1 ≤ r i) (hs : ∀ i, r i ≤ s i)
    (hu : ∀ n ∈ feasible m T, value d u n ≤ 1)
    (hv : ∀ n ∈ feasible m T, value d v n ≤ 1)
    (hx : ∀ i, 16*(1+|a i|)*(s i-r i) ≤ u i)
    (hy : ∀ i, 16*s i*|b i-a i| ≤ v i) :
    ∃ z q : ι → ℝ,
      (∀ i, 1 ≤ z i ∧ overlap (r i) (-r i*a i) (z i) (q i) ∈ Icc (0:ℝ) 1) ∧
      (∑ i, w i*(Cov.ref (s i) (-s i*b i)).loss (Cov.ref (z i) (q i))) ≤ E/64 ∧
      ∀ t ∈ feasible m T, (∑ i, t i*(1-overlap (r i) (-r i*a i) (z i) (q i))) ≤ 1/256 := by
  obtain ⟨n,hn,ho⟩ := maximizer hm hT hd (meanSignal u v)
  have hp := fun i => (hr i).trans (hs i)
  exact joint_pair hr hp (fun i =>
    merge_gap (hs i) (zero_le_one.trans (hp i)) (hx i) (hy i))
    hw hd hE hE0 hn ho (merged_value hd hn (hu n hn) (hv n hn))

end ModularTime.Gowdy.Design
