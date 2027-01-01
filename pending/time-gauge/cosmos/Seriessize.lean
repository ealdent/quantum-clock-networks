import Strongweak
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Analysis.SpecificLimits.Normed

/- **Series of powers in several variables, and the size of what acts on them.**

A series is a function `u` on the powers `β : ι →₀ ℕ` with values in a real normed space. This file has the slope of a series (`D`), the inverse of the slope along one direction `o` (`I`), the product with a series of operators (`conv`), and a size (`big`) in which all of them are bounded.

**What is proved.** The size `big o K τ s k u` is the sum of `‖u β‖` with the weight `∑ₘ (K s)ᵐ / m! · τⁿ sᴹ · n! (M + m)! / (n + M + m + k)!`, where `n = β o` and `M` is the degree of `β` in the other directions. A slope along `o` costs `τ⁻¹` and raises `k` by one (`big_D`). A slope along another direction, or a factor `K`, costs `s⁻¹` and raises `k` by one (`big_D`, `big_K`). The inverse slope along `o` gains `τ` and lowers `k` by one (`big_I`). The product with a series of operators costs the size of that series (`big_conv`). So a factor `K` is counted like a slope, and no bound grows with `K`.

**What this does not show.** Nothing is said here about functions. That is in `Seriesvalue`. -/
namespace Seriessize
open scoped ENNReal
open Finset

/-! ### Sums of numbers that may be infinite -/

/-- A sum is bounded if each term is bounded by a term of the other sum, and no term of the other sum is used twice. -/
theorem push {P Q : Type*} {a : P → ℝ≥0∞} {b : Q → ℝ≥0∞} {f : P → Q} (hf : Function.Injective f) (c : ℝ≥0∞) (h : ∀ p, a p ≤ c * b (f p)) : ∑' p, a p ≤ c * ∑' q, b q :=
  calc ∑' p, a p ≤ ∑' p, c * b (f p) := ENNReal.tsum_le_tsum h
    _ = c * ∑' p, b (f p) := ENNReal.tsum_mul_left
    _ ≤ c * ∑' q, b q := mul_le_mul_left' (ENNReal.tsum_comp_le_tsum_of_injective hf b) c

/-- The same when the terms of the first sum are zero outside the range of a map. -/
theorem pull {P Q : Type*} {a : P → ℝ≥0∞} {b : Q → ℝ≥0∞} {g : Q → P} (hg : Function.Injective g) (c : ℝ≥0∞) (z : ∀ p, p ∉ Set.range g → a p = 0) (h : ∀ q, a (g q) ≤ c * b q) : ∑' p, a p ≤ c * ∑' q, b q := by
  rw [← hg.tsum_eq (fun p hp => by_contra fun hr => hp (z p hr)), ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum h

/-- A sum over all pairs is the sum over the totals of the pairs with that total. -/
theorem anti {A : Type*} [AddMonoid A] [HasAntidiagonal A] (φ : A × A → ℝ≥0∞) : ∑' β, ∑ p ∈ antidiagonal β, φ p = ∑' p, φ p := by
  rw [← (sigmaAntidiagonalEquivProd (A := A)).tsum_eq, ENNReal.tsum_sigma']
  exact tsum_congr fun β => (Finset.tsum_subtype (antidiagonal β) φ).symm

/-- A step that is used for each bound: a real inequality gives one for the extended numbers. -/
theorem step {x y c z : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x * y ≤ c * z) (e : ℝ≥0∞) : ENNReal.ofReal x * (ENNReal.ofReal y * e) ≤ ENNReal.ofReal c * (ENNReal.ofReal z * e) := by
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul hc]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal h) e

/-! ### The numbers in the weight -/

/-- `n! L! / (n + L + k)!`. -/
noncomputable def fr (k n L : ℕ) : ℝ := (n.factorial * L.factorial : ℝ) / ((n + L + k).factorial : ℝ)

theorem fr_pos (k n L : ℕ) : 0 < fr k n L := by unfold fr; positivity

theorem fr_other (k n L : ℕ) : fr k n (L + 1) = fr (k + 1) n L * (L + 1) := by
  unfold fr
  rw [show n + (L + 1) + k = n + L + (k + 1) by omega, Nat.factorial_succ L]
  push_cast
  ring

theorem fr_own (k n L : ℕ) : fr k (n + 1) L = fr (k + 1) n L * (n + 1) := by
  unfold fr
  rw [show n + 1 + L + k = n + L + (k + 1) by omega, Nat.factorial_succ n]
  push_cast
  ring

theorem fr_le (k n L : ℕ) : fr (k + 1) n L ≤ fr k n L := by
  unfold fr
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact_mod_cast Nat.factorial_le (by omega)

theorem fac2 (a c d : ℕ) : (a + c).factorial * (a + d).factorial ≤ a.factorial * (a + c + d).factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show a + (c + 1) = a + c + 1 by omega, show a + c + 1 + d = a + c + d + 1 by omega, Nat.factorial_succ (a + c), Nat.factorial_succ (a + c + d)]
    calc (a + c + 1) * (a + c).factorial * (a + d).factorial = (a + c + 1) * ((a + c).factorial * (a + d).factorial) := by ring
      _ ≤ (a + c + d + 1) * (a.factorial * (a + c + d).factorial) := Nat.mul_le_mul (by omega) ih
      _ = a.factorial * ((a + c + d + 1) * (a + c + d).factorial) := by ring

theorem fr_add (k n n' L L' : ℕ) : fr k (n + n') (L + L') ≤ fr k n L := by
  unfold fr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := fac2 n n' (L + k)
  have h2 := fac2 L L' (n + n' + k)
  rw [show n + (L + k) = n + L + k by omega, show n + n' + (L + k) = n + n' + L + k by omega] at h1
  rw [show L + (n + n' + k) = n + n' + L + k by omega, show L + L' + (n + n' + k) = n + n' + (L + L') + k by omega] at h2
  have h3 : (n + n').factorial * (L + L').factorial * (n + L + k).factorial * (n + n' + L + k).factorial ≤ n.factorial * L.factorial * (n + n' + (L + L') + k).factorial * (n + n' + L + k).factorial :=
    calc (n + n').factorial * (L + L').factorial * (n + L + k).factorial * (n + n' + L + k).factorial
        = ((n + n').factorial * (n + L + k).factorial) * ((L + L').factorial * (n + n' + L + k).factorial) := by ring
      _ ≤ (n.factorial * (n + n' + L + k).factorial) * (L.factorial * (n + n' + (L + L') + k).factorial) := Nat.mul_le_mul h1 h2
      _ = _ := by ring
  exact_mod_cast Nat.le_of_mul_le_mul_right h3 (Nat.factorial_pos _)

theorem fr_one (n L : ℕ) : fr 0 n L ≤ 1 := by
  unfold fr
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n L)

theorem fr_half (n L : ℕ) : (1 / 2 : ℝ) ^ (n + L) ≤ fr 0 n L := by
  unfold fr
  rw [le_div_iff₀ (by positivity), one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
  have := Nat.choose_le_two_pow (n + L) L
  have e := Nat.add_choose_mul_factorial_mul_factorial n L
  calc (((n + L + 0).factorial : ℕ) : ℝ) = (((n + L).choose L * n.factorial * L.factorial : ℕ) : ℝ) := by rw [e]; rfl
    _ ≤ ((2 ^ (n + L) * n.factorial * L.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
    _ = 2 ^ (n + L) * (n.factorial * L.factorial : ℝ) := by push_cast; ring

/-- One term of the weight. `n` is the power of the direction `o`, `M` the degree in the other directions, `m` the power of `K`. -/
noncomputable def wt (K τ s : ℝ) (k n M m : ℕ) : ℝ := (K * s) ^ m / m.factorial * (τ ^ n * s ^ M) * fr k n (M + m)

section
variable {K τ s : ℝ}

theorem wt_nonneg (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hs : 0 ≤ s) (k n M m : ℕ) : 0 ≤ wt K τ s k n M m := by
  have := (fr_pos k n (M + m)).le
  unfold wt
  positivity

theorem wt_other (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hs : 0 < s) (k n M m : ℕ) {x : ℝ} (hx : x ≤ M) : wt K τ s (k + 1) n M m * (x + 1) ≤ s⁻¹ * wt K τ s k n (M + 1) m := by
  have e : s⁻¹ * wt K τ s k n (M + 1) m = wt K τ s (k + 1) n M m * ((M + m : ℕ) + 1) := by
    unfold wt
    rw [show M + 1 + m = M + m + 1 by omega, fr_other, pow_succ]
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg hK hτ hs.le _ _ _ _)
  push_cast
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem wt_own (hτ : 0 < τ) (k n M m : ℕ) : wt K τ s (k + 1) n M m * (n + 1) = τ⁻¹ * wt K τ s k (n + 1) M m := by
  unfold wt
  rw [fr_own, pow_succ]
  field_simp

theorem wt_K (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hs : 0 < s) (k n M m : ℕ) : wt K τ s (k + 1) n M m * K ≤ s⁻¹ * wt K τ s k n M (m + 1) := by
  have e : s⁻¹ * wt K τ s k n M (m + 1) = wt K τ s (k + 1) n M m * K * (((M + m : ℕ) + 1) / ((m : ℝ) + 1)) := by
    unfold wt
    rw [show M + (m + 1) = M + m + 1 by omega, fr_other, pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  rw [e]
  refine le_mul_of_one_le_right (mul_nonneg (wt_nonneg hK hτ hs.le _ _ _ _) hK) ?_
  rw [one_le_div (by positivity)]
  push_cast
  have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  linarith

theorem wt_le (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hs : 0 ≤ s) (k n M m : ℕ) : wt K τ s (k + 1) n M m ≤ wt K τ s k n M m := by
  unfold wt
  exact mul_le_mul_of_nonneg_left (fr_le _ _ _) (by positivity)

theorem wt_add (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hs : 0 ≤ s) (k n n' M M' m : ℕ) : wt K τ s k (n + n') (M + M') m ≤ τ ^ n' * s ^ M' * wt K τ s k n M m := by
  unfold wt
  have := fr_add k n n' (M + m) M'
  rw [show M + m + M' = M + M' + m by omega] at this
  calc (K * s) ^ m / m.factorial * (τ ^ (n + n') * s ^ (M + M')) * fr k (n + n') (M + M' + m)
      ≤ (K * s) ^ m / m.factorial * (τ ^ (n + n') * s ^ (M + M')) * fr k n (M + m) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by rw [pow_add, pow_add]; ring

theorem wt_low (hτ : 0 ≤ τ) (hs : 0 ≤ s) (n M : ℕ) : (min τ s / 2) ^ (n + M) ≤ wt K τ s 0 n M 0 := by
  unfold wt
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, add_zero]
  have h0 : 0 ≤ min τ s := le_min hτ hs
  calc (min τ s / 2) ^ (n + M) = (min τ s) ^ n * (min τ s) ^ M * (1 / 2) ^ (n + M) := by rw [div_eq_mul_one_div, mul_pow, pow_add]
    _ ≤ τ ^ n * s ^ M * fr 0 n M := by
      have a := pow_le_pow_left₀ h0 (min_le_left τ s) n
      have b := pow_le_pow_left₀ h0 (min_le_right τ s) M
      have := fr_half n M
      gcongr

theorem wt_up (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hτs : τ ≤ s) (n M m : ℕ) : wt K τ s 0 n M m ≤ (K * s) ^ m / m.factorial * s ^ (n + M) := by
  unfold wt
  have hs : 0 ≤ s := hτ.trans hτs
  have a := pow_le_pow_left₀ hτ hτs n
  calc (K * s) ^ m / m.factorial * (τ ^ n * s ^ M) * fr 0 n (M + m) ≤ (K * s) ^ m / m.factorial * (s ^ n * s ^ M) * 1 := by
        have := fr_one n (M + m)
        have := (fr_pos 0 n (M + m)).le
        gcongr
    _ = _ := by rw [pow_add, mul_one]
end

/-! ### Series and what acts on them -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The degree of a power. -/
def tot (β : ι →₀ ℕ) : ℕ := ∑ i, β i

/-- The degree of a power in the directions other than `o`. -/
def rest (o : ι) (β : ι →₀ ℕ) : ℕ := ∑ i ∈ univ.erase o, β i

theorem tot_rest (o : ι) (β : ι →₀ ℕ) : tot β = β o + rest o β := (Finset.add_sum_erase univ (fun i => β i) (mem_univ o)).symm

theorem rest_add (o : ι) (β γ : ι →₀ ℕ) : rest o (β + γ) = rest o β + rest o γ := by simp [rest, Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem tot_add (β γ : ι →₀ ℕ) : tot (β + γ) = tot β + tot γ := by simp [tot, Finset.sum_add_distrib]

theorem rest_own (o : ι) : rest o (Finsupp.single o 1) = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finsupp.single_apply, if_neg (Finset.ne_of_mem_erase hi).symm]

theorem rest_other {o j : ι} (h : j ≠ o) : rest o (Finsupp.single j 1) = 1 := by
  unfold rest
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [Finsupp.single_apply, if_neg (Ne.symm hi)]) (fun hj => absurd (Finset.mem_erase.mpr ⟨h, mem_univ j⟩) hj), Finsupp.single_eq_same]

theorem le_rest {o j : ι} (h : j ≠ o) (β : ι →₀ ℕ) : β j ≤ rest o β :=
  Finset.single_le_sum (f := fun i => β i) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨h, mem_univ j⟩)

/-- The size of a series with the radius `τ` in the direction `o` and `s` in the others. -/
noncomputable def wsize {F : Type*} [NormedAddCommGroup F] (o : ι) (τ s : ℝ) (g : (ι →₀ ℕ) → F) : ℝ≥0∞ := ∑' δ, ENNReal.ofReal (τ ^ δ o * s ^ rest o δ) * ‖g δ‖ₑ

/-- The size of a series with the radius `r` in all directions. -/
noncomputable def size {F : Type*} [NormedAddCommGroup F] (r : ℝ) (g : (ι →₀ ℕ) → F) : ℝ≥0∞ := ∑' δ, ENNReal.ofReal (r ^ tot δ) * ‖g δ‖ₑ

/-- **The size with weights.** A factor `K` is counted like a slope in one more direction, whose power is `m`. -/
noncomputable def big (o : ι) (K τ s : ℝ) (k : ℕ) (u : (ι →₀ ℕ) → W) : ℝ≥0∞ := ∑' p : (ι →₀ ℕ) × ℕ, ENNReal.ofReal (wt K τ s k (p.1 o) (rest o p.1) p.2) * ‖u p.1‖ₑ

/-- **The slope of a series** along the direction `i`. -/
noncomputable def D (i : ι) : ((ι →₀ ℕ) → W) →L[ℝ] ((ι →₀ ℕ) → W) :=
  ContinuousLinearMap.pi fun β => ((β i : ℝ) + 1) • ContinuousLinearMap.proj (β + Finsupp.single i 1)

omit [Fintype ι] [DecidableEq ι] in
theorem D_apply (i : ι) (u : (ι →₀ ℕ) → W) (β : ι →₀ ℕ) : D i u β = ((β i : ℝ) + 1) • u (β + Finsupp.single i 1) := rfl

/-- **The inverse of the slope** along `o`: the series with this slope and without terms of the power zero in `o`. -/
noncomputable def I (o : ι) : ((ι →₀ ℕ) → W) →L[ℝ] ((ι →₀ ℕ) → W) :=
  ContinuousLinearMap.pi fun β => if β o = 0 then 0 else ((β o : ℝ))⁻¹ • ContinuousLinearMap.proj (β - Finsupp.single o 1)

omit [Fintype ι] [DecidableEq ι] in
theorem I_zero (o : ι) (u : (ι →₀ ℕ) → W) {β : ι →₀ ℕ} (h : β o = 0) : I o u β = 0 := by
  simp [I, h]

omit [Fintype ι] [DecidableEq ι] in
theorem I_succ (o : ι) (u : (ι →₀ ℕ) → W) (β : ι →₀ ℕ) : I o u (β + Finsupp.single o 1) = ((β o : ℝ) + 1)⁻¹ • u β := by
  simp [I]

/-- **The product** of a series of operators with a series. -/
noncomputable def conv (g : (ι →₀ ℕ) → W →L[ℝ] W) : ((ι →₀ ℕ) → W) →L[ℝ] ((ι →₀ ℕ) → W) :=
  ContinuousLinearMap.pi fun β => ∑ p ∈ antidiagonal β, (g p.1).comp (ContinuousLinearMap.proj p.2)

omit [Fintype ι] in
theorem conv_apply (g : (ι →₀ ℕ) → W →L[ℝ] W) (u : (ι →₀ ℕ) → W) (β : ι →₀ ℕ) : conv g u β = ∑ p ∈ antidiagonal β, g p.1 (u p.2) := by
  simp [conv, ContinuousLinearMap.sum_apply]

/-- **A slope or a factor `K`.** `none` is the factor `K`, `some i` the slope along `i`. -/
noncomputable def dd (K : ℝ) : Option ι → ((ι →₀ ℕ) → W) →L[ℝ] ((ι →₀ ℕ) → W)
  | none => K • ContinuousLinearMap.id ℝ _
  | some i => D i

/-- What a slope or a factor `K` costs. -/
noncomputable def cost (o : ι) (τ s : ℝ) (c : Option ι) : ℝ := if c = some o then τ⁻¹ else s⁻¹

section
variable {o : ι} {K τ s : ℝ}

/-- A slope or a factor `K` costs `cost` and one step of the weight. -/
theorem big_dd (hK : 0 ≤ K) (hτ : 0 < τ) (hs : 0 < s) (k : ℕ) (c : Option ι) (u : (ι →₀ ℕ) → W) : big o K τ s (k + 1) (dd K c u) ≤ ENNReal.ofReal (cost o τ s c) * big o K τ s k u := by
  rcases c with _ | j
  · refine push (f := fun p : (ι →₀ ℕ) × ℕ => (p.1, p.2 + 1)) (fun p q h => by simpa [Prod.ext_iff] using h) _ fun p => ?_
    have e : ‖dd K (none : Option ι) u p.1‖ₑ = ENNReal.ofReal K * ‖u p.1‖ₑ := by
      show ‖K • u p.1‖ₑ = _
      rw [enorm_smul, Real.enorm_eq_ofReal hK]
    rw [e, cost, if_neg (by simp)]
    exact step (wt_nonneg hK hτ.le hs.le _ _ _ _) (inv_nonneg.mpr hs.le) (wt_K hK hτ.le hs _ _ _ _) _
  · refine push (f := fun p : (ι →₀ ℕ) × ℕ => (p.1 + Finsupp.single j 1, p.2)) (fun p q h => by simpa [Prod.ext_iff] using h) _ fun p => ?_
    have e : ‖dd K (some j) u p.1‖ₑ = ENNReal.ofReal ((p.1 j : ℝ) + 1) * ‖u (p.1 + Finsupp.single j 1)‖ₑ := by
      show ‖((p.1 j : ℝ) + 1) • u (p.1 + Finsupp.single j 1)‖ₑ = _
      rw [enorm_smul, Real.enorm_eq_ofReal (by positivity)]
    rw [e, cost]
    by_cases h : j = o
    · subst h
      rw [if_pos rfl]
      refine step (wt_nonneg hK hτ.le hs.le _ _ _ _) (inv_nonneg.mpr hτ.le) (le_of_eq ?_) _
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, rest_add, rest_own, add_zero]
      exact wt_own hτ _ _ _ _
    · rw [if_neg (by simpa using h)]
      refine step (wt_nonneg hK hτ.le hs.le _ _ _ _) (inv_nonneg.mpr hs.le) ?_ _
      simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg h, add_zero, rest_add, rest_other h]
      exact wt_other hK hτ.le hs _ _ _ _ (by exact_mod_cast le_rest h p.1)

/-- The inverse slope gains `τ` and one step of the weight. -/
theorem big_I (hK : 0 ≤ K) (hτ : 0 < τ) (hs : 0 < s) (k : ℕ) (u : (ι →₀ ℕ) → W) : big o K τ s k (I o u) ≤ ENNReal.ofReal τ * big o K τ s (k + 1) u := by
  refine pull (g := fun p : (ι →₀ ℕ) × ℕ => (p.1 + Finsupp.single o 1, p.2)) (fun p q h => by simpa [Prod.ext_iff] using h) _ (fun p hp => ?_) fun p => ?_
  · have : p.1 o = 0 := by
      by_contra h
      refine hp ⟨(p.1 - Finsupp.single o 1, p.2), Prod.ext ?_ rfl⟩
      refine tsub_add_cancel_of_le (Finsupp.le_def.mpr fun i => ?_)
      rw [Finsupp.single_apply]
      split_ifs with hi
      · subst hi; omega
      · exact Nat.zero_le _
    rw [I_zero o u this, enorm_zero, mul_zero]
  · have e : ‖I o u (p.1 + Finsupp.single o 1)‖ₑ = ENNReal.ofReal ((p.1 o : ℝ) + 1)⁻¹ * ‖u p.1‖ₑ := by
      rw [I_succ, enorm_smul, Real.enorm_eq_ofReal (by positivity)]
    rw [e]
    refine step (wt_nonneg hK hτ.le hs.le _ _ _ _) hτ.le (le_of_eq ?_) _
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, rest_add, rest_own, add_zero]
    have := wt_own (K := K) (s := s) hτ k (p.1 o) (rest o p.1) p.2
    have h1 : ((p.1 o : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    field_simp at this
    linarith

omit [NormedSpace ℝ W] in
/-- A weight of a higher step is smaller. -/
theorem big_le (hK : 0 ≤ K) (hτ : 0 < τ) (hs : 0 < s) (k : ℕ) (u : (ι →₀ ℕ) → W) : big o K τ s (k + 1) u ≤ big o K τ s k u :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_right' (ENNReal.ofReal_le_ofReal (wt_le hK hτ.le hs.le _ _ _ _)) _

/-- The product with a series of operators costs the size of that series. -/
theorem big_conv (hK : 0 ≤ K) (hτ : 0 < τ) (hs : 0 < s) (k : ℕ) (g : (ι →₀ ℕ) → W →L[ℝ] W) (u : (ι →₀ ℕ) → W) : big o K τ s k (conv g u) ≤ wsize o τ s g * big o K τ s k u := by
  unfold big
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod', ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun (a : ι →₀ ℕ) (b : ℕ) => _), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  calc ∑' β : ι →₀ ℕ, ENNReal.ofReal (wt K τ s k (β o) (rest o β) m) * ‖conv g u β‖ₑ
      ≤ ∑' β : ι →₀ ℕ, ∑ p ∈ antidiagonal β, (ENNReal.ofReal (τ ^ p.1 o * s ^ rest o p.1) * ‖g p.1‖ₑ) * (ENNReal.ofReal (wt K τ s k (p.2 o) (rest o p.2) m) * ‖u p.2‖ₑ) := by
        refine ENNReal.tsum_le_tsum fun β => ?_
        rw [conv_apply]
        refine (mul_le_mul_left' (enorm_sum_le _ _) _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        rw [← mem_antidiagonal.mp hp]
        have h1 : ‖g p.1 (u p.2)‖ₑ ≤ ‖g p.1‖ₑ * ‖u p.2‖ₑ := (g p.1).le_opNorm_enorm _
        have h2 : ENNReal.ofReal (wt K τ s k ((p.1 + p.2) o) (rest o (p.1 + p.2)) m) ≤ ENNReal.ofReal (τ ^ p.1 o * s ^ rest o p.1) * ENNReal.ofReal (wt K τ s k (p.2 o) (rest o p.2) m) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finsupp.add_apply, rest_add, add_comm (p.1 o), add_comm (rest o p.1)]
          exact wt_add hK hτ.le hs.le _ _ _ _ _ _
        calc _ ≤ (ENNReal.ofReal (τ ^ p.1 o * s ^ rest o p.1) * ENNReal.ofReal (wt K τ s k (p.2 o) (rest o p.2) m)) * (‖g p.1‖ₑ * ‖u p.2‖ₑ) := mul_le_mul' h2 h1
          _ = _ := by ring
    _ = ∑' p : (ι →₀ ℕ) × (ι →₀ ℕ), (ENNReal.ofReal (τ ^ p.1 o * s ^ rest o p.1) * ‖g p.1‖ₑ) * (ENNReal.ofReal (wt K τ s k (p.2 o) (rest o p.2) m) * ‖u p.2‖ₑ) := anti _
    _ = wsize o τ s g * ∑' β : ι →₀ ℕ, ENNReal.ofReal (wt K τ s k (β o) (rest o β) m) * ‖u β‖ₑ := by
        rw [ENNReal.tsum_prod', wsize, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun γ => by dsimp only; exact ENNReal.tsum_mul_left

omit [NormedSpace ℝ W] in
theorem big_add (k : ℕ) (u v : (ι →₀ ℕ) → W) : big o K τ s k (u + v) ≤ big o K τ s k u + big o K τ s k v := by
  unfold big
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun p => by rw [← mul_add]; exact mul_le_mul_left' (enorm_add_le _ _) _

omit [NormedSpace ℝ W] in
theorem big_neg (k : ℕ) (u : (ι →₀ ℕ) → W) : big o K τ s k (-u) = big o K τ s k u := by
  unfold big
  exact tsum_congr fun p => by rw [Pi.neg_apply, enorm_neg]

omit [NormedSpace ℝ W] in
theorem big_zero (k : ℕ) : big o K τ s k (0 : (ι →₀ ℕ) → W) = 0 := by
  unfold big
  simp

omit [NormedSpace ℝ W] in
theorem big_sum {κ : Type*} (t : Finset κ) (k : ℕ) (u : κ → (ι →₀ ℕ) → W) : big o K τ s k (∑ c ∈ t, u c) ≤ ∑ c ∈ t, big o K τ s k (u c) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [big_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (big_add k _ _).trans (add_le_add le_rfl ih)

omit [NormedSpace ℝ W] in
/-- The size with weights is at most the usual size times a number that depends on `K`. -/
theorem big_size (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hτs : τ ≤ s) (u : (ι →₀ ℕ) → W) : big o K τ s 0 u ≤ (∑' m : ℕ, ENNReal.ofReal ((K * s) ^ m / m.factorial)) * size s u := by
  unfold big size
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun β => ?_
  have hs : 0 ≤ s := hτ.trans hτs
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), tot_rest o β]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (wt_up hK hτ hτs _ _ _)) _

/-- The number that depends on `K` is finite. -/
theorem exp_fin (x : ℝ) (hx : 0 ≤ x) : (∑' m : ℕ, ENNReal.ofReal (x ^ m / m.factorial)) ≠ ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (Real.summable_pow_div_factorial x)]
  exact ENNReal.ofReal_ne_top

omit [NormedSpace ℝ W] in
/-- The usual size with a smaller radius is at most the size with weights. -/
theorem size_big (hτ : 0 ≤ τ) (hs : 0 ≤ s) (u : (ι →₀ ℕ) → W) : size (min τ s / 2) u ≤ big o K τ s 0 u := by
  have := push (a := fun β : ι →₀ ℕ => ENNReal.ofReal ((min τ s / 2) ^ tot β) * ‖u β‖ₑ) (b := fun p : (ι →₀ ℕ) × ℕ => ENNReal.ofReal (wt K τ s 0 (p.1 o) (rest o p.1) p.2) * ‖u p.1‖ₑ) (f := fun β => (β, 0)) (fun p q h => by simpa using h) 1 fun β => ?_
  · simpa [size, big] using this
  · dsimp only
    rw [one_mul, tot_rest o β]
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (wt_low hτ hs _ _)) _
end

#print axioms push
#print axioms pull
#print axioms anti
#print axioms step
#print axioms fr_pos
#print axioms fr_other
#print axioms fr_own
#print axioms fr_le
#print axioms fac2
#print axioms fr_add
#print axioms fr_one
#print axioms fr_half
#print axioms wt_nonneg
#print axioms wt_other
#print axioms wt_own
#print axioms wt_K
#print axioms wt_le
#print axioms wt_add
#print axioms wt_low
#print axioms wt_up
#print axioms tot_rest
#print axioms rest_add
#print axioms tot_add
#print axioms rest_own
#print axioms rest_other
#print axioms le_rest
#print axioms D_apply
#print axioms I_zero
#print axioms I_succ
#print axioms conv_apply
#print axioms big_dd
#print axioms big_I
#print axioms big_le
#print axioms big_conv
#print axioms big_add
#print axioms big_neg
#print axioms big_zero
#print axioms big_sum
#print axioms big_size
#print axioms exp_fin
#print axioms size_big
end Seriessize
