import ModularTime.AreaMarkBlock

/-! Average over any list of pairs with distinct starts and
distinct ends. The normalization always counts the entire clock. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Real Matrix Finset
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1200000

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
  {u v : K → I} {c err : I → ℝ} {r f : K → ℝ} {k q : ℝ}

theorem pair_subset (hu : Function.Injective u) (hc : ∀ i, 0 ≤ c i) :
    (∑ l, c (u l)) ≤ ∑ i, c i := by
  rw [← sum_image (s:=univ) hu.injOn]
  exact sum_le_univ_sum_of_nonneg hc

theorem pair_both (hu : Function.Injective u) (hv : Function.Injective v)
    (hc : ∀ i, 0 ≤ c i) : (∑ l, (c (u l)+c (v l))) ≤ 2 * ∑ i, c i := by
  rw [sum_add_distrib,two_mul]
  exact add_le_add (pair_subset hu hc) (pair_subset hv hc)

omit [DecidableEq I] in
theorem sqrt_total (he : ∀ i, 0 ≤ err i) :
    (∑ i, √(err i)) ≤ √(Fintype.card I : ℝ) * √(∑ i, err i) := by
  simpa using sum_sqrt_mul_sqrt_le univ (fun _ : I => by norm_num : ∀ _ : I, (0:ℝ) ≤ 1) he

theorem mean_count (hu : Function.Injective u) (hv : Function.Injective v)
    (he : ∀ i, 0 ≤ err i) (hf : ∀ l, q*f l ≤ √(err (u l))+√(err (v l))) :
    q * (∑ l, f l) ≤ 2 * (√(Fintype.card I : ℝ) * √(∑ i, err i)) := by
  rw [mul_sum]
  refine (sum_le_sum (fun l _ => hf l)).trans ?_
  exact (pair_both (c:=fun i => √(err i)) hu hv (fun i => sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (sqrt_total he) (by norm_num))

theorem price_count (hu : Function.Injective u) (hv : Function.Injective v)
    (hc : ∀ i, 0 ≤ c i) (hk : 0 ≤ k)
    (hr : ∀ l, r l ≤ f l + k/8*(c (u l) + c (v l))) :
    (∑ l, r l) ≤ (∑ l, f l) + k/4 * ∑ i, c i := by
  refine (sum_le_sum (fun l _ => hr l)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (pair_both hu hv hc) hk]

def average {X : Type*} [Fintype X] (m : ℕ) (f : X → ℝ) :=
  (∑ x, f x)/(m:ℝ)

theorem mean_obstruction [Nonempty I] (hu : Function.Injective u) (hv : Function.Injective v)
    (he : ∀ i, 0 ≤ err i) (hc : ∀ i, 0 ≤ c i) (hk : 0 ≤ k) (hq : 0 < q)
    (hr : ∀ l, r l ≤ f l + k/8*(c (u l) + c (v l)))
    (hf : ∀ l, q*f l ≤ √(err (u l))+√(err (v l))) :
    average (Fintype.card I) r ≤
      2/q * √(average (Fintype.card I) err) + k/4 * average (Fintype.card I) c := by
  let m : ℝ := Fintype.card I
  have hm : 0 < m := by unfold m; positivity
  have hi : 0 ≤ ∑ i, err i := sum_nonneg (fun i _ => he i)
  have h := mean_count hu hv he hf
  have h1 : (∑ l, f l)/m ≤ 2/q * (√(∑ i, err i)/√m) := by
    calc
      _ ≤ (2*(√m*√(∑ i, err i))/q)/m :=
        div_le_div_of_nonneg_right ((le_div_iff₀' hq).mpr h) hm.le
      _ = _ := by
        have hp := Real.sq_sqrt hm.le
        field_simp
        rw [hp,mul_comm]
  unfold average
  apply (div_le_div_of_nonneg_right (price_count hu hv hc hk hr) hm.le).trans
  rw [add_div,sqrt_div hi,mul_div_assoc]
  exact add_le_add h1 le_rfl

end ModularTime.Gowdy.HistoryReader.Marks
