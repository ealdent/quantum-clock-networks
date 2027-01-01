import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- **Which energies a state can supply.** On the page before, the energy was minus the logarithm of the weight. Why this one? Suppose a rule turns the weight of a state into its energy. Two demands are natural. A state with a smaller weight gets a higher energy, or at least not a lower one. And for two parts that have nothing to do with each other, where the weights are multiplied, the energies add up. This page shows that only one rule is left, up to one positive factor. The factor is the temperature. -/
namespace Rulebook

/-- **There is only one rule.** `f` turns weights between zero and one into energies. It never gives a smaller weight the lower energy, and it adds up for independent parts. Then `f` is minus the logarithm times one constant. -/
theorem only {f : ℝ → ℝ} (add : ∀ p q, 0 < p → p ≤ 1 → 0 < q → q ≤ 1 → f (p * q) = f p + f q) (down : ∀ p q, 0 < p → p ≤ q → q ≤ 1 → f q ≤ f p) : ∃ T, 0 ≤ T ∧ ∀ p, 0 < p → p ≤ 1 → f p = -T * Real.log p := by
  set g : ℝ → ℝ := fun x => f (Real.exp (-x)) with hg
  have unit : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 := fun x hx => Real.exp_le_one_iff.mpr (by linarith)
  have gadd : ∀ x y, 0 ≤ x → 0 ≤ y → g (x + y) = g x + g y := fun x y hx hy => by
    simp only [hg]
    rw [neg_add, Real.exp_add, add _ _ (Real.exp_pos _) (unit x hx) (Real.exp_pos _) (unit y hy)]
  have gup : ∀ x y, 0 ≤ x → x ≤ y → g x ≤ g y := fun x y hx hxy => down _ _ (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith)) (unit x hx)
  have g0 : g 0 = 0 := by
    have := gadd 0 0 le_rfl le_rfl
    rw [add_zero] at this
    linarith
  have gn : ∀ (n : ℕ) x, 0 ≤ x → g (n * x) = n * g x := fun n x hx => by
    induction n with
    | zero => simp [g0]
    | succ n ih =>
      push_cast
      rw [add_mul, one_mul, gadd _ _ (by positivity) hx, ih]
      ring
  have g1 : 0 ≤ g 1 := g0 ▸ gup 0 1 le_rfl zero_le_one
  have near : ∀ x, 0 ≤ x → ∀ n : ℕ, |n * (g x - x * g 1)| ≤ g 1 := fun x hx n => by
    have m0 : 0 ≤ (n : ℝ) * x := by positivity
    have a := Nat.floor_le m0
    have b := (Nat.lt_floor_add_one ((n : ℝ) * x)).le
    have lo := gup _ _ (Nat.cast_nonneg _) a
    have hi := gup _ _ m0 b
    have e1 := gn ⌊(n : ℝ) * x⌋₊ 1 zero_le_one
    rw [mul_one] at e1
    have e2 := gn (⌊(n : ℝ) * x⌋₊ + 1) 1 zero_le_one
    rw [mul_one] at e2
    push_cast at e2
    rw [e1, gn n x hx] at lo
    rw [e2, gn n x hx] at hi
    have a' := mul_le_mul_of_nonneg_right a g1
    have b' := mul_le_mul_of_nonneg_right b g1
    rw [abs_le]
    constructor <;> nlinarith
  have lin : ∀ x, 0 ≤ x → g x = x * g 1 := fun x hx => by
    by_contra ne
    have d : 0 < |g x - x * g 1| := abs_pos.mpr (sub_ne_zero.mpr ne)
    obtain ⟨n, hn⟩ := exists_nat_gt (g 1 / |g x - x * g 1|)
    have := near x hx n
    rw [abs_mul, Nat.abs_cast] at this
    rw [div_lt_iff₀ d] at hn
    linarith
  refine ⟨g 1, g1, fun p p0 p1 => ?_⟩
  have l : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos p0.le p1)
  have := lin _ l
  simp only [hg, neg_neg, Real.exp_log p0] at this
  rw [this]
  simp only [hg]
  ring

/-- **The weights are those of heat.** If the rule is not trivial, the weight of a state is the exponential of minus its energy divided by the temperature. -/
theorem heat {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (is : ∀ p, 0 < p → p ≤ 1 → f p = -T * Real.log p) {p : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) : p = Real.exp (-(f p / T)) := by
  rw [is p p0 p1, show -(-T * Real.log p / T) = Real.log p by field_simp, Real.exp_log p0]

#print axioms only
#print axioms heat
end Rulebook
