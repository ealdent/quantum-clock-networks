import ModularTime.AreaMeterBound

/-! At most R coherent interactions per independently initialized meter.
Convert effective counts to charged allocations. These statements are
finite and do not require integrality of the optimized counts. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Finset Real
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι] {m T B R A : ℝ} {j x z γ : ι → ℝ}

def overhead (B : ℝ) (j : ι → ℝ) (i : ι) := 1+j i/B
def fee (B : ℝ) (j : ι → ℝ) (i : ι) := j i/overhead B j i

theorem lift_counts (hb : 0 < B) (hr : 0 ≤ R) (ht : R ≤ T) (hj : ∀ i, 0 < j i)
    (hz : z ∈ feasible m T) (hm : ∀ i, j i*z i ≤ m*B)
    (hcost : ∑ i, j i*z i ≤ R*B)
    : (fun i => overhead B j i*z i/2) ∈ allowed m T (R*B) (fee B j) := by
  let n (i : ι) := overhead B j i*z i/2
  have hp (i : ι) : 0 < overhead B j i := by unfold overhead; have := hj i; positivity
  have he (i : ι) : n i = (z i + j i*z i/B)/2 := by unfold n overhead; ring
  have hn : n ∈ allowed m T (R*B) (fee B j) := by
    refine ⟨⟨⟨fun i => div_nonneg (mul_nonneg (hp i).le (hz.1.1 i)) (by norm_num : (0:ℝ) ≤ 2),fun i => ?_⟩,?_⟩,?_⟩
    · change n i ≤ m
      rw [he]
      linarith only [show z i ≤ m from hz.1.2 i, (div_le_iff₀ hb).mpr (hm i)]
    · change ∑ i, n i ≤ T
      simp_rw [he]
      rw [← sum_div,sum_add_distrib,← sum_div]
      linarith only [show ∑ i, z i ≤ T from hz.2,(div_le_iff₀ hb).mpr hcost,ht]
    · have hf (i : ι) : fee B j i*n i = j i*z i/2 := by
        have := hp i
        unfold fee n
        field_simp
      change ∑ i, fee B j i*n i ≤ R*B
      simp_rw [hf]
      rw [← sum_div]
      linarith only [hcost,mul_nonneg hr hb.le]
  exact hn

theorem effective (hb : 0 < B) (hr : 0 ≤ R) (ht : R ≤ T) (hj : ∀ i, 0 < j i)
    (hz : z ∈ feasible m T) (hm : ∀ i, j i*z i ≤ m*B)
    (hcost : ∑ i, j i*z i ≤ R*B)
    (hmax : ∀ n ∈ allowed m T (R*B) (fee B j),
      ∑ i, n i*(γ i^2/overhead B j i) ≤ A) :
    ∑ i, z i*γ i^2 ≤ 2*A := by
  let n (i : ι) := overhead B j i*z i/2
  have hp (i : ι) : 0 < overhead B j i := by unfold overhead; have := hj i; positivity
  have hn := lift_counts hb hr ht hj hz hm hcost
  apply le_trans _ (mul_le_mul_of_nonneg_left (hmax n hn) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  have := hp i
  unfold n
  field_simp

/-- A single effective count simultaneously dominates the first two
overlap estimates below the per-mode cap and controls the remaining
high-frequency term by Cauchy--Schwarz. -/
theorem truncate {j n e : ℝ} (hj : 0 < j) (hn : 0 ≤ n) (hnm : n ≤ m)
    (hb : 0 < B) (he : 0 ≤ e) (hr : 0 ≤ R) :
    let u := min n (R*e/j)
    let z := min u (m*B/j)
    0 ≤ z ∧ z ≤ n ∧ j*z ≤ R*e ∧ j*z ≤ m*B ∧
      (z = u ∨ B*n/j ≤ z) := by
  intro u z
  have hm := hn.trans hnm
  have hu : 0 ≤ u := le_min hn (by positivity)
  refine ⟨le_min hu (by positivity), (min_le_left _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hj).mp ((min_le_left _ _).trans (min_le_right _ _))
  · rw [mul_comm]
    exact (le_div_iff₀ hj).mp (min_le_right _ _)
  · rcases le_total u (m*B/j) with h|h
    · exact Or.inl (min_eq_left h)
    · right
      unfold z
      rw [min_eq_right h, mul_comm B]
      gcongr

/-- The small difference of the two isometries can be charged with
factor R+1 while the old squared distance grows by at most 1+1/R. -/
theorem growth {a b : ℝ} (hr : 0 < R) :
    (a+b)^2 ≤ (1+1/R)*a^2 + (R+1)*b^2 := by
  field_simp
  linarith only [sq_nonneg (a-R*b)]

omit [Fintype ι] in
/-- Every entry of the next sorted group is at most the mean of the
previous full group. This controls the sum of meter noise scales. -/
theorem next_group (s : Finset ι) (hr : 0 < R) (hs : (s.card:ℝ) ≤ R) (ha : 0 ≤ A)
    (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 (A/R)) :
    √(∑ i ∈ s, x i ^ 2) ≤ A/√R := by
  have hl : ∑ i ∈ s, x i ^ 2 ≤ ∑ _i ∈ s, (A/R)^2 :=
    sum_le_sum fun i hi => pow_le_pow_left₀ (hx i hi).1 (hx i hi).2 _
  rw [sum_const,nsmul_eq_mul] at hl
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hl.trans ?_⟩
  rw [div_pow A (√R),Real.sq_sqrt hr.le]
  apply le_trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  field_simp
  exact le_rfl

end ModularTime.Gowdy.Design.Charge
