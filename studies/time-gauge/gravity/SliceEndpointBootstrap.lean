import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Positive coefficient bounds past an endpoint by finite sums only -/
noncomputable section
namespace ADM.Slice.Endpoint
open Filter Finset
set_option maxHeartbeats 850000

namespace Bootstrap

variable {f g H : ℕ → ℝ} {C R x ε : ℝ}

/-- Truncate strictly below degree N. -/
def cut (f : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ range N, f n * x^n

theorem cut_nonneg (hf : ∀ n, 0 ≤ f n) (hx : 0 ≤ x) (N : ℕ) :
    0 ≤ cut f N x :=
  sum_nonneg fun n _ => mul_nonneg (hf n) (pow_nonneg hx _)

theorem cut_mono (hf : ∀ n, 0 ≤ f n) (hx : 0 ≤ x) {N M : ℕ} (h : N ≤ M) :
    cut f N x ≤ cut f M x :=
  sum_le_sum_of_subset_of_nonneg (range_mono h)
    fun n _ _ => mul_nonneg (hf n) (pow_nonneg hx _)

private theorem triangle (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (N : ℕ) :
    (∑ n ∈ range N, ∑ k ∈ range (n+1), f k * g (n-k)) ≤
      (∑ k ∈ range N, f k) * ∑ n ∈ range N, g n := by
  have he := sum_Ico_Ico_comm 0 N (fun k n => f k * g (n-k))
  simp only [Nat.Ico_zero_eq_range] at he
  rw [← he,sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le N k)) (fun n _ _ => hg n)) (hf k)

/-- Products of truncations dominate the truncated convolution. -/
theorem cut_rec (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (hrec : ∀ n, C * g n = H n + ∑ k ∈ range (n+1), f k * g (n-k))
    (hx : 0 ≤ x) (N : ℕ) :
    C * cut g N x ≤ cut H N x + cut f N x * cut g N x := by
  have ht := triangle (f := fun k => f k * x^k) (g := fun k => g k * x^k)
    (fun k => mul_nonneg (hf k) (pow_nonneg hx _))
    (fun k => mul_nonneg (hg k) (pow_nonneg hx _)) N
  refine le_trans ?_ (add_le_add le_rfl ht)
  unfold cut
  rw [mul_sum,← sum_add_distrib]
  apply le_of_eq
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_assoc,hrec,add_mul,sum_mul]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [mul_mul_mul_comm (f k) (x^k),← pow_add,Nat.add_sub_of_le hkn]

/-- Eventual coefficient domination leaves a single bounded finite head. -/
theorem cut_head (hR : 0 ≤ R) (hg : ∀ n, 0 ≤ g n) (he : 0 ≤ ε)
    (hh : ∀ᶠ n in atTop, H n ≤ ε * g n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → x ≤ R+1 → ∀ N,
      cut H N x ≤ K + ε * cut g N x := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 hh
  let b (n : ℕ) := |H n| * (R+1)^n
  have hb (n : ℕ) : 0 ≤ b n :=
    mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _)
  refine ⟨∑ n ∈ range L, b n,sum_nonneg fun n _ => hb n,?_⟩
  intro x hx hxr N
  have hsum : ∑ n ∈ range N, (if n < L then b n else 0) ≤ ∑ n ∈ range L, b n := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (mem_filter.mp hn).2)
      fun n _ _ => hb n
  refine le_trans ?_ (add_le_add hsum le_rfl)
  unfold cut
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  split_ifs with hn
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg he (mul_nonneg (hg n) (pow_nonneg hx _)))
    exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hx hxr n) (pow_nonneg hx _) (abs_nonneg _)
  · rw [zero_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hL n (le_of_not_gt hn)) (pow_nonneg hx _)

/-- The extra derivative order allows control of the *next* truncation from
the previous one, avoiding a continuity argument in the radius. -/
theorem cut_step (hR : 0 ≤ R) (hx : R ≤ x) (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ n, 0 ≤ g n)
    (hrel : ∀ n : ℕ, ((n:ℝ)+2)*(n+1)*f (n+2) = g n) (N : ℕ) :
    cut f (N+1) x - cut f (N+1) R ≤ (x-R) * (f 1 + x * cut g N x) := by
  have hx0 := hR.trans hx
  have hdiff := sub_nonneg.mpr hx
  cases N with
  | zero => simp [cut]; exact mul_nonneg hdiff (hf 1)
  | succ N =>
    have hsum : ∑ n ∈ range N, f (n+2) * (x^(n+2)-R^(n+2)) ≤
        (x-R) * (x * cut g N x) := by
      unfold cut
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun n _ => ?_
      have hd := (le_abs_self _).trans (abs_pow_sub_pow_le x R (n+2))
      rw [abs_of_nonneg hdiff,abs_of_nonneg hx0,abs_of_nonneg hR,max_eq_left hx,
        show n+2-1=n+1 by omega,Nat.cast_add,Nat.cast_ofNat] at hd
      have hmul : ((n:ℝ)+2)*f (n+2) ≤ g n := by
        rw [← hrel,mul_right_comm]
        exact le_mul_of_one_le_right (mul_nonneg (by positivity) (hf _)) (by simp)
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left hd (hf _)
        _ = (x-R) * (x * (((n:ℝ)+2)*f (n+2) * x^n)) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hmul (pow_nonneg hx0 _)) hx0) hdiff
    have hmono := cut_mono hg hx0 (Nat.le_succ N)
    have hinc := hsum.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmono hx0) hdiff)
    unfold cut at hinc ⊢
    rw [← sum_sub_distrib,sum_range_succ',sum_range_succ']
    simp only [pow_zero,mul_one,sub_self,zero_add,add_zero,pow_one,← mul_sub]
    linarith only [hinc]

#print axioms cut_rec
#print axioms cut_head
#print axioms cut_step

end Bootstrap

open Bootstrap

/-- A positive gap at radius R forces bounded weighted coefficients at
some strictly larger radius, even if the input series is only given
through its finite truncations and the error coefficients can have signs. -/
theorem bootstrap {C R : ℝ} {f g H : ℕ → ℝ}
    (hR : 0 < R) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (h0 : f 0 = 0)
    (hrel : ∀ n : ℕ, ((n:ℝ)+2)*(n+1)*f (n+2) = g n)
    (hrec : ∀ n, C * g n = H n + ∑ k ∈ range (n+1), f k * g (n-k))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, H n ≤ ε * g n)
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ N, ∑ k ∈ range N, f k * R^k ≤ C - δ) :
    ∃ x : ℝ, R < x ∧ ∃ B : ℝ, ∀ n, g n * x^n ≤ B := by
  obtain ⟨δ,hδ,hgap⟩ := hgap
  let ε := δ/4
  have he : 0 < ε := by unfold ε; positivity
  have hδ4 : δ = 4*ε := by unfold ε; ring
  obtain ⟨K,hK,hhead⟩ := cut_head hR.le hg he.le (hsmall ε he)
  let B := K/ε
  have hB : 0 ≤ B := div_nonneg hK he.le
  let L := f 1 + (R+1)*B + 1
  have hL : 0 < L := by have := hf 1; unfold L; positivity
  let x := R + min 1 (ε/L)
  have hrx : R < x := lt_add_of_pos_right _ (lt_min one_pos (div_pos he hL))
  have hx : 0 < x := hR.trans hrx
  have hxr : x ≤ R+1 := add_le_add le_rfl (min_le_left _ _)
  have hxL : (x-R) * L ≤ ε := by
    apply (le_div_iff₀ hL).mp
    dsimp only [x]
    rw [add_sub_cancel_left]
    exact min_le_right _ _
  have bound (N : ℕ) (ha : cut f N x ≤ C-2*ε) : cut g N x ≤ B := by
    have hrecN := cut_rec hf hg hrec hx.le N
    have hmul := mul_le_mul_of_nonneg_right ha (cut_nonneg hg hx.le N)
    apply (le_div_iff₀ he).mpr
    linarith only [hrecN,hmul,hhead x hx.le hxr N]
  have gap (N : ℕ) : cut f N x ≤ C-2*ε := by
    induction N with
    | zero =>
      have hh := hgap 1
      simp [h0] at hh
      simp only [cut,range_zero,sum_empty]
      linarith only [hh,hδ4,he]
    | succ N ih =>
      have hmul : f 1 + x*cut g N x ≤ L := by
        have hm := mul_le_mul hxr (bound N ih) (cut_nonneg hg hx.le N)
          (by linarith only [hR] : 0 ≤ R+1)
        unfold L
        linarith only [hm]
      have hstep := (cut_step hR.le hrx.le hf hg hrel N).trans
        ((mul_le_mul_of_nonneg_left hmul (sub_nonneg.mpr hrx.le)).trans hxL)
      have ha : cut f (N+1) R ≤ C - δ := hgap _
      linarith only [hstep,ha,hδ4,he]
  refine ⟨x,hrx,B,fun n => ?_⟩
  have hh := bound (n+1) (gap (n+1))
  have hp := cut_nonneg hg hx.le n
  unfold cut at hh hp
  rw [sum_range_succ] at hh
  linarith only [hh,hp]

#print axioms bootstrap

end ADM.Slice.Endpoint
