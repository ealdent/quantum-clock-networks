import SplitCostDifference

/-! # Uniform bounds for both summands of the split ADM normal -/
noncomputable section
namespace ADM.Split.Cost
open TorusSpace SplitLimit SplitADM Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem minor (a b c d : I) :
    Estimate (.sub (.mul (q a b) (q c d)) (.mul (q a d) (q c b))) 2 0 2 :=
  ((pos _ _).mul (pos _ _)).sub ((pos _ _).mul (pos _ _))

private theorem cofactor (i j : I) : Estimate (cofE i j) 2 0 2 := by
  fin_cases i <;> fin_cases j <;>
    exact ((pos _ _).mul (pos _ _)).sub ((pos _ _).mul (pos _ _))

private theorem determinant : Estimate deltaE 3 0 2 :=
  ((pos _ _).mul (minor _ _ _ _)).sub ((pos _ _).mul (minor _ _ _ _)) |>.add
    ((pos _ _).mul (minor _ _ _ _))

private theorem lower (i j : I) : Estimate (loweredE i j) 3 0 2 :=
  Estimate.total fun _ => (pos _ _).mul (Estimate.total fun _ => (pos _ _).mul (mom _ _))

theorem kinetic_estimate : Estimate kinetic 10 0 2 :=
  (determinant.mul determinant).mul
    ((Estimate.pair mom lower).sub ((Estimate.pair pos mom).mul (Estimate.pair pos mom)).half_left)

private theorem first (a : Radius) (ha : ∀ n, a.steps n ≤ 2) (l i j : I) :
    Estimate (firstE a l i j) 1 1 2 :=
  (((deriv a ha _ _ _).add (deriv a ha _ _ _)).sub (deriv a ha _ _ _)).half_left

private theorem firstD (a l i j : I) : Estimate (firstDE a l i j) 1 2 2 :=
  (((second _ _ _ _).add (second _ _ _ _)).sub (second _ _ _ _)).half_left

private theorem connection (a : Radius) (ha : ∀ n, a.steps n ≤ 2) (k i j : I) :
    Estimate (gammaE a k i j) 3 1 2 :=
  Estimate.total fun _ => (cofactor _ _).mul (first a ha _ _ _)

private theorem one (n : ℕ) : r1.steps n ≤ 2 := by change 1 ≤ 2; decide
private theorem two (n : ℕ) : r2.steps n ≤ 2 := le_rfl

private theorem connectionD (a k i j : I) : Estimate (gammaDE a k i j) 6 2 2 :=
  Estimate.total fun _ => (cofactor _ _).mul
    ((determinant.mul (firstD _ _ _ _)).sub
      (Estimate.total fun _ => (deriv r1 one _ _ _).mul (connection r2 two _ _ _)))

private theorem ric (i j : I) : Estimate (ricciE i j) 6 2 2 :=
  Estimate.total fun _ =>
    (((connectionD _ _ _ _).add
      ((Estimate.total fun _ => connection r1 one _ _ _).mul (connection r2 two _ _ _))).sub
      (Estimate.total fun _ => (connection r1 one _ _ _).mul (connection r2 two _ _ _))).sub
      (connectionD _ _ _ _)

theorem potential_estimate : Estimate potential 8 2 2 :=
  (Estimate.zero _ _ _ _).sub (Estimate.pair cofactor ric)

theorem mass_bounds : ∃ C : ℝ, 0 < C ∧ ∀ n (s : Site n),
    mass (expand n kinetic s) ≤ C ∧
    mass (expand n potential s) ≤ C * ((n+1:ℕ):ℝ)^2 := by
  obtain ⟨A,hA,ha⟩ := kinetic_estimate.growth
  obtain ⟨B,_,hb⟩ := potential_estimate.growth
  refine ⟨max A B,hA.trans_le (le_max_left _ _),fun n s => ⟨?_,?_⟩⟩
  · simpa only [pow_zero,mul_one] using
      (ha n s).trans (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity))
  exact (hb n s).trans (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity))

variable {n : ℕ} (s : Site n)

theorem kinetic_degree : (expand n kinetic s).Degree 10 := kinetic_estimate.degree n s
theorem potential_degree : (expand n potential s).Degree 8 := potential_estimate.degree n s

theorem kinetic_local : (expand n kinetic s).On (localWords s) := kinetic_estimate.support n s
theorem potential_local : (expand n potential s).On (localWords s) := potential_estimate.support n s

theorem potential_inside : (expand n potential s).On (inside s) :=
  (potential_local s).mono fun _ h => h.inside

theorem kinetic_inside : (expand n kinetic s).On (inside s) :=
  (kinetic_local s).mono fun _ h => h.inside

/-- Count ordered pairs of centers. The vanishing hypothesis must be proved
for the particular expression being estimated. -/
theorem sum_overlaps_le {M : ℝ} (hM : 0 ≤ M) (f : Site n → Site n → ℝ)
    (hbound : ∀ x y, f x y ≤ M) (hoff : ∀ x y, y ∉ overlaps x → f x y = 0) :
    (∑ x, ∑ y, f x y) ≤ count n * (729 * M) := by
  calc
    _ ≤ ∑ _x : Site n, 729 * M := by
      apply Finset.sum_le_sum
      intro x _
      rw [←Finset.sum_subset (Finset.subset_univ (overlaps x)) (fun y _ hy => hoff x y hy)]
      calc
        _ ≤ ∑ _y ∈ overlaps x, M := Finset.sum_le_sum fun y _ => hbound x y
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_overlaps x) hM
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_site]

#print axioms sum_overlaps_le
#print axioms kinetic_estimate
#print axioms potential_estimate
#print axioms mass_bounds
#print axioms kinetic_degree
#print axioms potential_degree
#print axioms kinetic_local
#print axioms potential_local
#print axioms potential_inside
#print axioms kinetic_inside
end ADM.Split.Cost
