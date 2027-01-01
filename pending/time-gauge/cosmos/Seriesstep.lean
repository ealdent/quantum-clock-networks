import Seriessize

/- **A series that solves one equation of second order, with a size that does not depend on `K`.**

The equation for a series `u` is `D o (D o u) + law K A B R u = 0`. In `law` stand the products of series of operators `A c c'`, `B c`, `R` with `u` after two, one or no steps. A step is a slope along a direction or a factor `K` (`Seriessize.dd`). The term `A (some o) (some o)` with two slopes along `o` has no constant part: that part is the `D o (D o u)` in front.

**What is proved.** If the series of operators have a finite size at the radius `ρ`, there is a radius `σ > 0` such that for every `K ≥ 0` and all series `φ₀`, `φ₁` of finite size at the radius `ρ` there is a series `u` of finite size at the radius `σ` that solves the equation, is `φ₀` at the power zero of `o` and has the slope `φ₁` there (`core`). The radius `σ` does not depend on `K`, `φ₀` or `φ₁`.

The proof writes the equation as `u = Φ - I o (I o (law u))` (`Seriessize.I` is the inverse slope). In the size `Seriessize.big` the second term is at most half of `u` (`half`), so the sum of all repeated terms converges (`fixed`).

**What this does not show.** The size of `u` at the radius `σ` is finite for each `K`, and the bound grows like an exponential of `K`. Nothing is said here about functions. -/
namespace Seriesstep
open scoped ENNReal
open Finset Seriessize

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ### Sizes with different radii -/

omit [DecidableEq ι] in
theorem size_mono {F : Type*} [NormedAddCommGroup F] {r ρ : ℝ} (hr : 0 ≤ r) (h : r ≤ ρ) (g : (ι →₀ ℕ) → F) : size r g ≤ size ρ g :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_right' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr h _)) _

theorem wsize_size {F : Type*} [NormedAddCommGroup F] (o : ι) {τ s ρ : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (h1 : τ ≤ ρ) (h2 : s ≤ ρ) (g : (ι →₀ ℕ) → F) : wsize o τ s g ≤ size ρ g :=
  ENNReal.tsum_le_tsum fun δ => mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by
    rw [tot_rest o δ, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hτ h1 _) (pow_le_pow_left₀ hs h2 _) (pow_nonneg hs _) (pow_nonneg (hτ.trans h1) _))) _

omit [DecidableEq ι] in
theorem tot_pos {δ : ι →₀ ℕ} (h : δ ≠ 0) : 1 ≤ tot δ := by
  by_contra h'
  refine h (Finsupp.ext fun i => ?_)
  have : tot δ = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp this) i (mem_univ i)

/-- A series without a constant part is small at a small radius. -/
theorem wsize_small {F : Type*} [NormedAddCommGroup F] (o : ι) {τ s ρ : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (h1 : τ ≤ s) (h2 : s ≤ ρ) (hρ : 0 < ρ) (g : (ι →₀ ℕ) → F) (g0 : g 0 = 0) : wsize o τ s g ≤ ENNReal.ofReal (s / ρ) * size ρ g := by
  unfold wsize size
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun δ => ?_
  by_cases hδ : δ = 0
  · rw [hδ, g0, enorm_zero, mul_zero, mul_zero, mul_zero]
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
    have hq : s / ρ ≤ 1 := (div_le_one hρ).mpr h2
    have hq0 : 0 ≤ s / ρ := by positivity
    calc τ ^ δ o * s ^ rest o δ ≤ s ^ δ o * s ^ rest o δ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ h1 _) (by positivity)
      _ = (s / ρ) ^ tot δ * ρ ^ tot δ := by rw [← pow_add, ← tot_rest, ← mul_pow, div_mul_cancel₀ _ hρ.ne']
      _ ≤ (s / ρ) ^ 1 * ρ ^ tot δ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq (tot_pos hδ)) (by positivity)
      _ = s / ρ * ρ ^ tot δ := by rw [pow_one]

/-! ### The equation for a series -/

/-- **What stands in the equation besides the two slopes along `o`.** `A c c'` stands at two steps, `B c` at one step and `R` at none. A step is a slope or a factor `K`. -/
noncomputable def law (K : ℝ) (A : Option ι → Option ι → (ι →₀ ℕ) → W →L[ℝ] W) (B : Option ι → (ι →₀ ℕ) → W →L[ℝ] W) (R : (ι →₀ ℕ) → W →L[ℝ] W) : ((ι →₀ ℕ) → W) →L[ℝ] ((ι →₀ ℕ) → W) :=
  ∑ c, ∑ c', conv (A c c') * dd K c' * dd K c + ∑ c, conv (B c) * dd K c + conv R

theorem law_apply (K : ℝ) (A : Option ι → Option ι → (ι →₀ ℕ) → W →L[ℝ] W) (B : Option ι → (ι →₀ ℕ) → W →L[ℝ] W) (R : (ι →₀ ℕ) → W →L[ℝ] W) (u : (ι →₀ ℕ) → W) :
    law K A B R u = ∑ c, ∑ c', conv (A c c') (dd K c' (dd K c u)) + ∑ c, conv (B c) (dd K c u) + conv R u := by
  simp [law, ContinuousLinearMap.sum_apply]

section
variable {o : ι} {K τ s : ℝ} {A : Option ι → Option ι → (ι →₀ ℕ) → W →L[ℝ] W} {B : Option ι → (ι →₀ ℕ) → W →L[ℝ] W} {R : (ι →₀ ℕ) → W →L[ℝ] W}

/-- The size of what stands in the equation, two steps of the weight higher. -/
theorem big_law (hK : 0 ≤ K) (hτ : 0 < τ) (hs : 0 < s) (u : (ι →₀ ℕ) → W) : big o K τ s 2 (law K A B R u) ≤
    (∑ c, ∑ c', wsize o τ s (A c c') * (ENNReal.ofReal (cost o τ s c') * ENNReal.ofReal (cost o τ s c)) + ∑ c, wsize o τ s (B c) * ENNReal.ofReal (cost o τ s c) + wsize o τ s R) * big o K τ s 0 u := by
  have h1 : big o K τ s 2 (∑ c, ∑ c', conv (A c c') (dd K c' (dd K c u))) ≤ ∑ c, ∑ c', wsize o τ s (A c c') * (ENNReal.ofReal (cost o τ s c') * ENNReal.ofReal (cost o τ s c)) * big o K τ s 0 u :=
    (big_sum _ _ _).trans (Finset.sum_le_sum fun c _ => (big_sum _ _ _).trans (Finset.sum_le_sum fun c' _ =>
      calc big o K τ s 2 (conv (A c c') (dd K c' (dd K c u))) ≤ wsize o τ s (A c c') * big o K τ s 2 (dd K c' (dd K c u)) := big_conv hK hτ hs _ _ _
        _ ≤ wsize o τ s (A c c') * (ENNReal.ofReal (cost o τ s c') * big o K τ s 1 (dd K c u)) := mul_le_mul_left' (big_dd hK hτ hs _ _ _) _
        _ ≤ wsize o τ s (A c c') * (ENNReal.ofReal (cost o τ s c') * (ENNReal.ofReal (cost o τ s c) * big o K τ s 0 u)) := mul_le_mul_left' (mul_le_mul_left' (big_dd hK hτ hs _ _ _) _) _
        _ = _ := by ring))
  have h2 : big o K τ s 2 (∑ c, conv (B c) (dd K c u)) ≤ ∑ c, wsize o τ s (B c) * ENNReal.ofReal (cost o τ s c) * big o K τ s 0 u :=
    (big_sum _ _ _).trans (Finset.sum_le_sum fun c _ =>
      calc big o K τ s 2 (conv (B c) (dd K c u)) ≤ wsize o τ s (B c) * big o K τ s 2 (dd K c u) := big_conv hK hτ hs _ _ _
        _ ≤ wsize o τ s (B c) * big o K τ s 1 (dd K c u) := mul_le_mul_left' (big_le hK hτ hs _ _) _
        _ ≤ wsize o τ s (B c) * (ENNReal.ofReal (cost o τ s c) * big o K τ s 0 u) := mul_le_mul_left' (big_dd hK hτ hs _ _ _) _
        _ = _ := by ring)
  have h3 : big o K τ s 2 (conv R u) ≤ wsize o τ s R * big o K τ s 0 u :=
    (big_conv hK hτ hs _ _ _).trans (mul_le_mul_left' ((big_le hK hτ hs _ _).trans (big_le hK hτ hs _ _)) _)
  rw [law_apply, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.sum_mul]
  exact (big_add _ _ _).trans (add_le_add ((big_add _ _ _).trans (add_le_add h1 h2)) h3)

omit [Fintype ι] in
theorem cost_nonneg (o : ι) (hτ : 0 < τ) (hs : 0 < s) (c : Option ι) : 0 ≤ cost o τ s c := by
  unfold cost
  split_ifs <;> positivity

omit [Fintype ι] in
theorem cost_le (o : ι) (hτ : 0 < τ) (hτs : τ ≤ s) (c : Option ι) : cost o τ s c ≤ τ⁻¹ := by
  unfold cost
  split_ifs
  · exact le_rfl
  · exact inv_anti₀ hτ hτs

theorem le_sq (hτ : 0 < τ) (hτs : τ ≤ s) (hs1 : s ≤ 1) : τ ≤ τ / s ^ 2 ∧ τ / s ≤ τ / s ^ 2 := by
  have hs : 0 < s := hτ.trans_le hτs
  have h2 : s ^ 2 ≤ s := by nlinarith
  exact ⟨by rw [le_div_iff₀ (by positivity)]; nlinarith, div_le_div_of_nonneg_left hτ.le (by positivity) h2⟩

omit [Fintype ι] in
theorem two_cost (hτ : 0 < τ) (hτs : τ ≤ s) (hs1 : s ≤ 1) {c c' : Option ι} (h : ¬(c = some o ∧ c' = some o)) : τ * τ * (cost o τ s c' * cost o τ s c) ≤ τ / s ^ 2 := by
  have hs : 0 < s := hτ.trans_le hτs
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ τ⁻¹ → y = s⁻¹ → τ * τ * (x * y) ≤ τ / s ^ 2 := fun x y hx hxτ hy => by
    subst hy
    refine le_trans ?_ (le_sq hτ hτs hs1).2
    calc τ * τ * (x * s⁻¹) ≤ τ * τ * (τ⁻¹ * s⁻¹) := by gcongr
      _ = τ / s := by field_simp
  by_cases hc : c = some o
  · have hc' : c' ≠ some o := fun h' => h ⟨hc, h'⟩
    rw [mul_comm (cost o τ s c')]
    exact key _ _ (cost_nonneg o hτ hs c) (cost_le o hτ hτs c) (by rw [cost, if_neg hc'])
  · exact key _ _ (cost_nonneg o hτ hs c') (cost_le o hτ hτs c') (by rw [cost, if_neg hc])

/-- **The second term of the equation is at most half of the series**, if the radii are small. Here the factor at the size does not depend on `K`. -/
theorem small {ρ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hsρ : s ≤ ρ) (h0 : A (some o) (some o) 0 = 0) :
    ENNReal.ofReal τ * ENNReal.ofReal τ * (∑ c, ∑ c', wsize o τ s (A c c') * (ENNReal.ofReal (cost o τ s c') * ENNReal.ofReal (cost o τ s c)) + ∑ c, wsize o τ s (B c) * ENNReal.ofReal (cost o τ s c) + wsize o τ s R)
      ≤ ENNReal.ofReal (s / ρ + τ / s ^ 2) * (∑ c, ∑ c', size ρ (A c c') + ∑ c, size ρ (B c) + size ρ R) := by
  have hs : 0 < s := hτ.trans_le hτs
  have p1 : 0 ≤ s / ρ := by positivity
  have p2 : 0 ≤ τ / s ^ 2 := by positivity
  have e1 : ENNReal.ofReal (τ / s ^ 2) ≤ ENNReal.ofReal (s / ρ + τ / s ^ 2) := ENNReal.ofReal_le_ofReal (by linarith)
  have e2 : ENNReal.ofReal (s / ρ) ≤ ENNReal.ofReal (s / ρ + τ / s ^ 2) := ENNReal.ofReal_le_ofReal (by linarith)
  have ws : ∀ g : (ι →₀ ℕ) → W →L[ℝ] W, wsize o τ s g ≤ size ρ g := fun g => wsize_size o hτ.le hs.le (hτs.trans hsρ) hsρ g
  rw [mul_add, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (add_le_add (Finset.sum_le_sum fun c _ => ?_) (Finset.sum_le_sum fun c _ => ?_)) ?_
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    by_cases h : c = some o ∧ c' = some o
    · obtain ⟨rfl, rfl⟩ := h
      have : ENNReal.ofReal τ * ENNReal.ofReal τ * (ENNReal.ofReal (cost o τ s (some o)) * ENNReal.ofReal (cost o τ s (some o))) = 1 := by
        rw [← ENNReal.ofReal_mul hτ.le, ← ENNReal.ofReal_mul (cost_nonneg o hτ hs _), ← ENNReal.ofReal_mul (by positivity), cost, if_pos rfl]
        rw [show τ * τ * (τ⁻¹ * τ⁻¹) = 1 by field_simp, ENNReal.ofReal_one]
      calc ENNReal.ofReal τ * ENNReal.ofReal τ * (wsize o τ s (A (some o) (some o)) * (ENNReal.ofReal (cost o τ s (some o)) * ENNReal.ofReal (cost o τ s (some o))))
          = wsize o τ s (A (some o) (some o)) * (ENNReal.ofReal τ * ENNReal.ofReal τ * (ENNReal.ofReal (cost o τ s (some o)) * ENNReal.ofReal (cost o τ s (some o)))) := by ring
        _ = wsize o τ s (A (some o) (some o)) := by rw [this, mul_one]
        _ ≤ ENNReal.ofReal (s / ρ) * size ρ (A (some o) (some o)) := wsize_small o hτ.le hs.le hτs hsρ hρ _ h0
        _ ≤ _ := mul_le_mul_right' e2 _
    · have : ENNReal.ofReal τ * ENNReal.ofReal τ * (ENNReal.ofReal (cost o τ s c') * ENNReal.ofReal (cost o τ s c)) ≤ ENNReal.ofReal (τ / s ^ 2) := by
        rw [← ENNReal.ofReal_mul hτ.le, ← ENNReal.ofReal_mul (cost_nonneg o hτ hs _), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (two_cost hτ hτs hs1 h)
      calc ENNReal.ofReal τ * ENNReal.ofReal τ * (wsize o τ s (A c c') * (ENNReal.ofReal (cost o τ s c') * ENNReal.ofReal (cost o τ s c)))
          = (ENNReal.ofReal τ * ENNReal.ofReal τ * (ENNReal.ofReal (cost o τ s c') * ENNReal.ofReal (cost o τ s c))) * wsize o τ s (A c c') := by ring
        _ ≤ ENNReal.ofReal (s / ρ + τ / s ^ 2) * size ρ (A c c') := mul_le_mul' (this.trans e1) (ws _)
  · have : ENNReal.ofReal τ * ENNReal.ofReal τ * ENNReal.ofReal (cost o τ s c) ≤ ENNReal.ofReal (τ / s ^ 2) := by
      rw [← ENNReal.ofReal_mul hτ.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_sq hτ hτs hs1).1)
      calc τ * τ * cost o τ s c ≤ τ * τ * τ⁻¹ := mul_le_mul_of_nonneg_left (cost_le o hτ hτs c) (by positivity)
        _ = τ := by field_simp
    calc ENNReal.ofReal τ * ENNReal.ofReal τ * (wsize o τ s (B c) * ENNReal.ofReal (cost o τ s c))
        = (ENNReal.ofReal τ * ENNReal.ofReal τ * ENNReal.ofReal (cost o τ s c)) * wsize o τ s (B c) := by ring
      _ ≤ ENNReal.ofReal (s / ρ + τ / s ^ 2) * size ρ (B c) := mul_le_mul' (this.trans e1) (ws _)
  · have : ENNReal.ofReal τ * ENNReal.ofReal τ ≤ ENNReal.ofReal (τ / s ^ 2) := by
      rw [← ENNReal.ofReal_mul hτ.le]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_sq hτ hτs hs1).1)
      have : τ ≤ 1 := hτs.trans hs1
      nlinarith
    exact mul_le_mul' (this.trans e1) (ws _)

/-- **What the equation is turned into**: minus the inverse slope, twice, of what stands in the equation. -/
noncomputable def back (o : ι) (K : ℝ) (A : Option ι → Option ι → (ι →₀ ℕ) → W →L[ℝ] W) (B : Option ι → (ι →₀ ℕ) → W →L[ℝ] W) (R : (ι →₀ ℕ) → W →L[ℝ] W) : ((ι →₀ ℕ) → W) →L[ℝ] ((ι →₀ ℕ) → W) :=
  -(I o * I o * law K A B R)

theorem back_apply (u : (ι →₀ ℕ) → W) : back o K A B R u = -(I o (I o (law K A B R u))) := rfl

/-- With small radii the turned equation halves the size, for every `K ≥ 0`. -/
theorem half {ρ : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (hτ : 0 < τ) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hsρ : s ≤ ρ) (h0 : A (some o) (some o) 0 = 0)
    (hS : ENNReal.ofReal (s / ρ + τ / s ^ 2) * (∑ c, ∑ c', size ρ (A c c') + ∑ c, size ρ (B c) + size ρ R) ≤ 2⁻¹) (u : (ι →₀ ℕ) → W) :
    big o K τ s 0 (back o K A B R u) ≤ 2⁻¹ * big o K τ s 0 u := by
  have hs : 0 < s := hτ.trans_le hτs
  rw [back_apply, big_neg]
  calc big o K τ s 0 (I o (I o (law K A B R u))) ≤ ENNReal.ofReal τ * big o K τ s 1 (I o (law K A B R u)) := big_I hK hτ hs _ _
    _ ≤ ENNReal.ofReal τ * (ENNReal.ofReal τ * big o K τ s 2 (law K A B R u)) := mul_le_mul_left' (big_I hK hτ hs _ _) _
    _ ≤ ENNReal.ofReal τ * (ENNReal.ofReal τ * (_ * big o K τ s 0 u)) := mul_le_mul_left' (mul_le_mul_left' (big_law hK hτ hs u) _) _
    _ = (ENNReal.ofReal τ * ENNReal.ofReal τ * _) * big o K τ s 0 u := by ring
    _ ≤ 2⁻¹ * big o K τ s 0 u := mul_le_mul_right' ((small hρ hτ hτs hs1 hsρ h0).trans hS) _
end

/-! ### The sum of all repeated terms -/

/-- **A map that halves the size has a series `Ψ = Φ + T Ψ` of finite size**, for every `Φ` of finite size. -/
theorem fixed [CompleteSpace W] {o : ι} {K τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) (T : ((ι →₀ ℕ) → W) →L[ℝ] ((ι →₀ ℕ) → W)) (hT : ∀ u, big o K τ s 0 (T u) ≤ 2⁻¹ * big o K τ s 0 u)
    (Φ : (ι →₀ ℕ) → W) (hΦ : big o K τ s 0 Φ ≠ ⊤) : ∃ Ψ, Ψ = Φ + T Ψ ∧ big o K τ s 0 Ψ ≠ ⊤ := by
  set v : ℕ → (ι →₀ ℕ) → W := fun m => T^[m] Φ with hv
  have v1 : ∀ m, v (m + 1) = T (v m) := fun m => Function.iterate_succ_apply' _ _ _
  have b : ∀ m, big o K τ s 0 (v m) ≤ 2⁻¹ ^ m * big o K τ s 0 Φ := by
    intro m
    induction m with
    | zero => simp [hv]
    | succ m ih =>
      rw [v1, pow_succ', mul_assoc]
      exact (hT _).trans (mul_le_mul_left' ih _)
  have S : ∑' m, big o K τ s 0 (v m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum b)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top (by simp) hΦ
  have ω : ∀ β : ι →₀ ℕ, ENNReal.ofReal (wt K τ s 0 (β o) (rest o β) 0) ≠ 0 := fun β => by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    have : 0 < min τ s := lt_min hτ hs
    exact lt_of_lt_of_le (by positivity) (wt_low hτ.le hs.le _ _)
  have sm : ∀ β, Summable fun m => v m β := fun β => by
    have : ∑' m, ‖v m β‖ₑ ≠ ⊤ := fun h => by
      refine S (top_unique ?_)
      calc ⊤ = ENNReal.ofReal (wt K τ s 0 (β o) (rest o β) 0) * ∑' m, ‖v m β‖ₑ := by rw [h, ENNReal.mul_top (ω β)]
        _ = ∑' m, ENNReal.ofReal (wt K τ s 0 (β o) (rest o β) 0) * ‖v m β‖ₑ := ENNReal.tsum_mul_left.symm
        _ ≤ ∑' m, big o K τ s 0 (v m) := ENNReal.tsum_le_tsum fun m => ENNReal.le_tsum (f := fun p : (ι →₀ ℕ) × ℕ => ENNReal.ofReal (wt K τ s 0 (p.1 o) (rest o p.1) p.2) * ‖v m p.1‖ₑ) (β, 0)
    have r := ENNReal.summable_toReal this
    simp only [toReal_enorm] at r
    exact r.of_norm
  have hsum : HasSum v (fun β => ∑' m, v m β) := Pi.hasSum.mpr fun β => (sm β).hasSum
  refine ⟨fun β => ∑' m, v m β, ?_, ?_⟩
  · have h1 : HasSum (fun m => v (m + 1)) (T fun β => ∑' m, v m β) := by
      simpa only [v1] using T.hasSum hsum
    have h2 := (hasSum_nat_add_iff' 1).mpr hsum
    rw [Finset.sum_range_one] at h2
    rw [h1.unique h2]
    simp [hv]
  · refine ne_top_of_le_ne_top S ?_
    unfold big
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_left' enorm_tsum_le_tsum_enorm _

/-! ### The series that solves the equation -/

omit [Fintype ι] [DecidableEq ι] in
/-- The inverse slope has the slope one started with. -/
theorem D_I (o : ι) (u : (ι →₀ ℕ) → W) : D o (I o u) = u := by
  funext β
  rw [D_apply, I_succ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- The part of a series with the power zero of `o`. -/
def flat (o : ι) (φ : (ι →₀ ℕ) → W) : (ι →₀ ℕ) → W := fun β => if β o = 0 then φ β else 0

omit [Fintype ι] [DecidableEq ι] in
theorem D_flat (o : ι) (φ : (ι →₀ ℕ) → W) : D o (flat o φ) = 0 := by
  funext β
  rw [D_apply, flat, if_neg (by simp), smul_zero, Pi.zero_apply]

omit [DecidableEq ι] [NormedSpace ℝ W] in
theorem size_flat (o : ι) (r : ℝ) (φ : (ι →₀ ℕ) → W) : size r (flat o φ) ≤ size r φ :=
  ENNReal.tsum_le_tsum fun β => mul_le_mul_left' (by unfold flat; split_ifs <;> simp) _

/-- **A series that solves the equation, in a region that does not depend on `K`.** The series of operators have a finite size at the radius `ρ`, and the one at two slopes along `o` has no constant part. Then there is a radius `σ` such that for every `K ≥ 0` and all `φ₀`, `φ₁` of finite size at the radius `ρ` a series `u` of finite size at the radius `σ` solves the equation, is `φ₀` at the power zero of `o` and has the slope `φ₁` there. -/
theorem core [CompleteSpace W] (o : ι) {ρ : ℝ} (hρ : 0 < ρ) (A : Option ι → Option ι → (ι →₀ ℕ) → W →L[ℝ] W) (B : Option ι → (ι →₀ ℕ) → W →L[ℝ] W) (R : (ι →₀ ℕ) → W →L[ℝ] W)
    (hA : ∀ c c', size ρ (A c c') ≠ ⊤) (hB : ∀ c, size ρ (B c) ≠ ⊤) (hR : size ρ R ≠ ⊤) (h0 : A (some o) (some o) 0 = 0) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ K : ℝ, 0 ≤ K → ∀ φ₀ φ₁ : (ι →₀ ℕ) → W, size ρ φ₀ ≠ ⊤ → size ρ φ₁ ≠ ⊤ →
      ∃ u : (ι →₀ ℕ) → W, size σ u ≠ ⊤ ∧ D o (D o u) + law K A B R u = 0 ∧ ∀ β, β o = 0 → u β = φ₀ β ∧ D o u β = φ₁ β := by
  set S : ℝ≥0∞ := ∑ c, ∑ c', size ρ (A c c') + ∑ c, size ρ (B c) + size ρ R with hSdef
  have hS : S ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, hR⟩
    · exact (ENNReal.sum_lt_top.mpr fun c _ => ENNReal.sum_lt_top.mpr fun c' _ => (hA c c').lt_top).ne
    · exact (ENNReal.sum_lt_top.mpr fun c _ => (hB c).lt_top).ne
  set N : ℝ := 4 * (S.toReal + 1) with hN
  have hN1 : 1 ≤ N := by have := ENNReal.toReal_nonneg (a := S); linarith
  have hN0 : 0 < N := by linarith
  set s : ℝ := min 1 (ρ / N) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsρ' : s ≤ ρ / N := min_le_right _ _
  have hsρ : s ≤ ρ := hsρ'.trans (div_le_self hρ.le hN1)
  set τ : ℝ := s ^ 3 / N with hτ
  have hτ0 : 0 < τ := by positivity
  have hτs : τ ≤ s := by
    rw [hτ, div_le_iff₀ hN0]
    have : s ^ 3 ≤ s := by
      have : s ^ 2 ≤ 1 := by nlinarith
      nlinarith
    nlinarith
  have hε : ENNReal.ofReal (s / ρ + τ / s ^ 2) * S ≤ 2⁻¹ := by
    have e1 : s / ρ ≤ 1 / N := by rw [div_le_div_iff₀ hρ hN0]; rw [le_div_iff₀ hN0] at hsρ'; linarith
    have e2 : τ / s ^ 2 ≤ 1 / N := by
      rw [hτ, div_div, div_le_div_iff₀ (by positivity) hN0, show s ^ 3 * N = s * (N * s ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right hs1 (by positivity)
    have e3 : (s / ρ + τ / s ^ 2) * S.toReal ≤ 1 / 2 := by
      have hS0 := ENNReal.toReal_nonneg (a := S)
      have e4 : 2 / N = 1 / N + 1 / N := by ring
      have : s / ρ + τ / s ^ 2 ≤ 2 / N := by linarith
      calc (s / ρ + τ / s ^ 2) * S.toReal ≤ 2 / N * S.toReal := mul_le_mul_of_nonneg_right this hS0
        _ ≤ 1 / 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ hN0]; linarith
    calc ENNReal.ofReal (s / ρ + τ / s ^ 2) * S = ENNReal.ofReal ((s / ρ + τ / s ^ 2) * S.toReal) := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hS]
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal e3
      _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  have hm : 0 < min τ s := lt_min hτ0 hs0
  refine ⟨min τ s / 2, by positivity, fun K hK φ₀ φ₁ h₀ h₁ => ?_⟩
  have fin : ∀ φ : (ι →₀ ℕ) → W, size ρ φ ≠ ⊤ → big o K τ s 0 (flat o φ) ≠ ⊤ := fun φ hφ =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (exp_fin _ (by positivity)) (ne_top_of_le_ne_top hφ ((size_flat o s φ).trans (size_mono hs0.le hsρ φ)))) (big_size hK hτ0.le hτs _)
  have hΦ : big o K τ s 0 (flat o φ₀ + I o (flat o φ₁)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := big o K τ s 0 (flat o φ₀) + ENNReal.ofReal τ * big o K τ s 0 (flat o φ₁)) (ENNReal.add_ne_top.mpr ⟨fin φ₀ h₀, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin φ₁ h₁)⟩) ?_
    exact (big_add _ _ _).trans (add_le_add le_rfl ((big_I hK hτ0 hs0 _ _).trans (mul_le_mul_left' (big_le hK hτ0 hs0 _ _) _)))
  obtain ⟨Ψ, hΨ, bΨ⟩ := fixed hτ0 hs0 (back o K A B R) (half hρ hK hτ0 hτs hs1 hsρ h0 hε) _ hΦ
  have d1 : D o Ψ = flat o φ₁ - I o (law K A B R Ψ) := by
    conv_lhs => rw [hΨ]
    rw [map_add, map_add, D_flat, D_I, back_apply, map_neg, D_I, zero_add, sub_eq_add_neg]
  refine ⟨Ψ, ne_top_of_le_ne_top bΨ (size_big hτ0.le hs0.le Ψ), ?_, fun β hβ => ⟨?_, ?_⟩⟩
  · rw [d1, map_sub, D_flat, D_I, zero_sub, neg_add_cancel]
  · rw [hΨ, Pi.add_apply, Pi.add_apply, back_apply, Pi.neg_apply, I_zero o _ hβ, I_zero o _ hβ, flat, if_pos hβ, add_zero, neg_zero, add_zero]
  · rw [d1, Pi.sub_apply, I_zero o _ hβ, flat, if_pos hβ, sub_zero]

#print axioms size_mono
#print axioms wsize_size
#print axioms tot_pos
#print axioms wsize_small
#print axioms law_apply
#print axioms big_law
#print axioms cost_nonneg
#print axioms cost_le
#print axioms le_sq
#print axioms two_cost
#print axioms small
#print axioms back_apply
#print axioms half
#print axioms fixed
#print axioms D_I
#print axioms D_flat
#print axioms size_flat
#print axioms core
end Seriesstep

#print axioms Seriesstep.core
