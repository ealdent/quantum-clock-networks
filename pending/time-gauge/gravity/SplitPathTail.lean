import SplitPathTailBound

/-! # Factorial tails for products of two normalized ADM generators -/
noncomputable section
namespace ADM.Split.Finite
open SplitWick TorusSpace Filter Finset
open Moment (CellPoly joint lapseCov)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- The exact limit of each fixed ordered product norm. -/
theorem ordered_norm (l : List R) (v : CellPoly) :
    Tendsto (fun j => ‖operators embed l j (embed v)‖) atTop
      (𝓝 (Real.sqrt ‖joint (l.reverse ++ l)‖ * ‖embed v‖)) := by
  have he (w : Space) : ‖⟪w,w⟫_ℂ‖ = ‖w‖^2 := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_of_nonneg (norm_nonneg _)]
  have hn := (ordered_moments l l v v).norm
  simp only [norm_mul,he] at hn
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (norm_nonneg _)] using hn.sqrt

def mixedSize (f g : R) (p q : ℕ) : ℝ :=
  Real.sqrt ‖joint ((lapseWord f g p q).reverse ++ lapseWord f g p q)‖

theorem mixed_norm (f g : R) (p q : ℕ) (v : CellPoly) :
    Tendsto (fun j => ‖((normalized embed f j ^ p) * (normalized embed g j ^ q)) (embed v)‖)
      atTop (𝓝 (mixedSize f g p q * ‖embed v‖)) := by
  simpa only [mixedSize,operators,lapseWord,List.map_append,List.map_replicate,
    List.prod_append,List.prod_replicate] using ordered_norm (lapseWord f g p q) v

private theorem factorial_sum (n : ℕ) (C : ℝ) :
    (∑ k ∈ range (n+1), C / (((n-k).factorial:ℝ) * (k.factorial:ℝ))) =
      (2:ℝ)^n / (n.factorial:ℝ) * C := by
  have h : (∑ k ∈ range (n+1), (n.choose k:ℝ)) = (2:ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [←h,Finset.sum_div,Finset.sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hk))]
  field_simp

theorem mixed_size_bound (f g : R) (n : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    (∑ k ∈ range (n+1), mixedSize f g (n-k) k * P /
      (((n-k).factorial:ℝ) * (k.factorial:ℝ))) ≤
      (2:ℝ)^n / (n.factorial:ℝ) * (Real.sqrt ‖IID.gaussian (pairMajorant f g : ℂ) (2*n)‖ * P) := by
  rw [←factorial_sum]
  refine sum_le_sum fun k hk => ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hP
  have hm := mixed_majorant f g (n-k) k
  rw [Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hk))] at hm
  exact Real.sqrt_le_sqrt hm

/-- First fix the order n, then let the grid grow. Only finitely many
joint moment limits are needed at each fixed order. -/
theorem mixed_tail (f g : R) (v : CellPoly) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      (∑ k ∈ range (n+1), ‖((normalized embed f j ^ (n-k)) * (normalized embed g j ^ k))
        (embed v)‖ / (((n-k).factorial:ℝ) * (k.factorial:ℝ))) < ε := by
  have ht := Recovery.tail_limit 2 (pairMajorant f g : ℂ) (norm_nonneg (embed v))
  simp only [Complex.norm_two] at ht
  filter_upwards [ht.eventually_lt_const hε] with n hn
  have hb := (mixed_size_bound f g n (norm_nonneg (embed v))).trans_lt hn
  exact (tendsto_finset_sum (range (n+1)) (fun k _ =>
    (mixed_norm f g (n-k) k v).div_const (((n-k).factorial:ℝ) * (k.factorial:ℝ)))).eventually_lt_const hb

#print axioms ordered_norm
#print axioms mixed_norm
#print axioms mixed_size_bound
#print axioms mixed_tail
end ADM.Split.Finite
