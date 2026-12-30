import ModularTime.Rank

/-! Matching scales for the pair of frequencies (1, √2). Time is
in cycles of the first transition and all distances are in turns. -/
namespace ModularTime.Pell
open Real
noncomputable section
variable {p q : ℤ} {δ x : ℝ}

def growth := 1+√2

theorem square : √(2:ℝ)^2 = 2 := sq_sqrt (by norm_num)

theorem bounds : 2 < growth ∧ growth < 5/2 := by
  unfold growth
  constructor <;> nlinarith [square,sqrt_nonneg (2:ℝ)]

theorem walk (n : ℕ) (x : ℝ) :
    ∃ p q : ℤ, |(p:ℝ)-x| ≤ 2*growth^n-1 ∧ |√2*p-q| * growth^n ≤ 1 := by
  have pos : 1 < growth := by linarith [bounds.1]
  have eg : 0 < growth := by linarith
  induction n generalizing x with
  | zero =>
    refine ⟨⌊x⌋,⌊√2 * (⌊x⌋:ℝ)⌋,?_,?_⟩
    · rw [abs_sub_le_iff,pow_zero]
      constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]
    rw [pow_zero,mul_one,abs_sub_le_iff]
    constructor <;> linarith [Int.floor_le (√2*(⌊x⌋:ℝ)),Int.lt_floor_add_one (√2*(⌊x⌋:ℝ))]
  | succ n ih =>
    obtain ⟨p,q,h,k⟩ := ih (x/growth)
    refine ⟨p+q,2*p+q,?_,?_⟩
    · have t : |√2*p-q| ≤ 1 :=
        (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ pos.le)).trans k
      rw [Int.cast_add,show (p:ℝ)+q-x=growth*(p-x/growth)-(√2*p-q) by
        rw [mul_sub,mul_div_cancel₀ _ eg.ne'];unfold growth;ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_pos eg,pow_succ]
      linarith [mul_le_mul_of_nonneg_left h eg.le,bounds.1]
    push_cast
    rw [pow_succ,mul_comm (growth^n),← mul_assoc,
      ← abs_of_pos eg, ← abs_mul,show (√(2:ℝ)*(p+q)-(2*p+q))*growth = -(√2*p-q) by
        unfold growth;linear_combination (p+q)*square,abs_neg]
    rwa [abs_of_pos eg]

/-- Uniformly in the target time x. -/
theorem cover (h : 0 < δ) (l : δ ≤ 1) (x : ℝ) :
    ∃ p q : ℤ, |(p:ℝ)-x| ≤ 5/δ ∧ |√2*p-q| < δ := by
  have e : 1 ≤ 1 / δ := (le_div_iff₀ h).mpr (by simpa)
  obtain ⟨n,a,b⟩ := exists_nat_pow_near e (show 1 < growth by linarith [bounds.1])
  obtain ⟨p,q,s,k⟩ := walk (n+1) x
  refine ⟨p,q,s.trans ?_,?_⟩
  · rw [pow_succ]
    have eg : 0 < growth := by linarith [bounds.1]
    have r := mul_le_mul a bounds.2.le eg.le (by positivity)
    rw [show 5/δ = 5*(1/δ) by ring]
    linarith
  by_contra! u
  exact (not_lt.mpr k) (lt_of_lt_of_le ((div_lt_iff₀' h).mp b)
    (mul_le_mul_of_nonneg_right u (by have := bounds.1; positivity)))

theorem separated (n : p ≠ 0) : 1 ≤ |(2:ℝ)*p^2-q^2| := by
  have h : (2:ℝ)*p^2-q^2 ≠ 0 := by
    have r (m : ℤ) : √(2:ℝ)*p ≠ m := fun e =>
      irrational_sqrt_two.ne_rational m p ((eq_div_iff (by exact_mod_cast n : (p:ℝ) ≠ 0)).mpr e)
    have a := sub_ne_zero.mpr (r q)
    have b := sub_ne_zero.mpr (r (-q))
    push_cast at b
    rw [show (2:ℝ)*p^2-q^2 = (√2*p-q)*(√2*p- -q) by
      linear_combination -(p:ℝ)^2*square]
    exact mul_ne_zero a b
  exact_mod_cast Int.one_le_abs (show (2:ℤ)*p^2-q^2 ≠ 0 by exact_mod_cast h)

theorem obstruction (n : p ≠ 0) (a : |x-p| ≤ δ) (b : |√2*x-q| ≤ δ) :
    1 ≤ (1+√2)*δ*(2*√2*|x|+(1+√2)*δ) := by
  have m : |√2*p-q| ≤ (1+√2)*δ := by
    rw [show √2*(p:ℝ)-q=(√2*x-q)-√2*(x-p) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    linarith [mul_le_mul_of_nonneg_left a (sqrt_nonneg 2)]
  have j : |√2*p+q| ≤ 2*√2*|x|+(1+√2)*δ := by
    rw [show √2*(p:ℝ)+q=2*√2*x-((√2*x-q)+√2*(x-p)) by ring]
    refine (abs_sub _ _).trans (le_trans (add_le_add le_rfl (abs_add_le _ _)) ?_)
    rw [abs_mul,abs_of_pos (show 0 < 2*√(2:ℝ) by positivity),abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    linarith [mul_le_mul_of_nonneg_left a (sqrt_nonneg 2)]
  apply (separated (q := q) n).trans
  rw [show (2:ℝ)*p^2-q^2 = (√2*p-q)*(√2*p+q) by
    linear_combination -(p:ℝ)^2*square, abs_mul]
  exact mul_le_mul m j (abs_nonneg _) ((abs_nonneg _).trans m)

end
end ModularTime.Pell
