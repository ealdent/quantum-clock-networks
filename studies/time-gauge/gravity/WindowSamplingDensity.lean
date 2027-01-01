import WindowSamplingRolle

/-! # High-density finite zero sets force vanishing

Bounding the factorial by a single positive term of the exponential series
avoids any asymptotic assumptions on the sampling constants.
-/
noncomputable section
open Filter
open scoped ContDiff Topology
namespace WindowSampling

private theorem factorial_bound {R B : ℝ} (hr : 0 < R) (hb : 0 ≤ B)
    (k : ℕ) (h : 4 * Real.exp 1 * R * B ≤ k) :
    R^k * (2*B)^k ≤ (1/2:ℝ)^k * (k.factorial : ℝ) := by
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h₁ : (k:ℝ)^k ≤ (Real.exp 1)^k * (k.factorial : ℝ) := by
    rw [← Real.exp_nat_mul,mul_one]
    exact (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg k) k)
  have e := Real.exp_pos 1
  have h₂ : R*(2*B) ≤ (1/2:ℝ) / Real.exp 1 * k := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ e).mpr
    linarith
  calc
    _ = (R*(2*B))^k := (mul_pow ..).symm
    _ ≤ ((1/2:ℝ) / Real.exp 1 * k)^k := pow_le_pow_left₀ (by positivity) h₂ _
    _ = ((1/2:ℝ) / Real.exp 1)^k * (k:ℝ)^k := mul_pow ..
    _ ≤ ((1/2:ℝ) / Real.exp 1)^k * ((Real.exp 1)^k * (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ e.ne']

/-- An explicit finite interpolation bound. The radius and the derivative
growth rate enter only through the required node count. -/
theorem decay {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {A R : ℝ} (ha : 0 < A) (hr : 0 < R)
    (hb : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n f x| ≤ A * R^n * (1 + |x|)^3)
    {B x : ℝ} (hx : |x| ≤ B) (S : Finset ℝ) (hs : ∀ y ∈ S, |y| ≤ B)
    (hz : ∀ y ∈ S, f y = 0) (hk : 4 * Real.exp 1 * R * B ≤ S.card) :
    |f x| ≤ A * (1+B)^3 * (1/2:ℝ)^S.card := by
  obtain ⟨y,hy,e⟩ := remainder hf hx S hs hz
  have hB := (abs_nonneg x).trans hx
  have hfac : 0 < (S.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos S.card
  have hd : |iteratedDeriv S.card f y| ≤ A * R^S.card * (1+B)^3 :=
    (hb _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_left hy 1) _) (by positivity))
  have hp : (∏ a ∈ S, |x-a|) ≤ (2*B)^S.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun a h =>
      (abs_sub _ _).trans (by linarith [hs a h])
  apply (mul_le_mul_iff_left₀ hfac).mp
  calc
    _ = |f x * (S.card.factorial : ℝ)| := by rw [abs_mul,abs_of_pos hfac]
    _ = |iteratedDeriv S.card f y| * ∏ a ∈ S, |x-a| := by
      rw [e,abs_mul,Finset.abs_prod]
    _ ≤ (A * R^S.card * (1+B)^3) * (2*B)^S.card :=
      mul_le_mul hd hp (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = A * (1+B)^3 * (R^S.card * (2*B)^S.card) := by ring
    _ ≤ A * (1+B)^3 * ((1/2:ℝ)^S.card * (S.card.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (factorial_bound hr hB _ hk) (by positivity)
    _ = _ := by ring

/-- Arbitrarily large linear densities on the expanding windows [-3N,3N]
suffice. No lower separation between the nodes is assumed. -/
theorem density_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {A R : ℝ} (ha : 0 < A) (hr : 0 < R)
    (hb : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n f x| ≤ A * R^n * (1 + |x|)^3)
    (hd : ∀ M : ℕ, ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℝ, S.card = N*M ∧
      (∀ y ∈ S, |y| ≤ 3*(N:ℝ)) ∧ (∀ y ∈ S, f y = 0)) :
    f = 0 := by
  funext x
  obtain ⟨M,hM⟩ := exists_nat_gt (12 * Real.exp 1 * R)
  have hm : 0 < M := by exact_mod_cast (show (0:ℝ) < M from lt_trans (by positivity) hM)
  have ht : Tendsto (fun N : ℕ => (A*64) * ((N:ℝ)^3 * (1/2:ℝ)^N)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 3 (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num)).const_mul (A*64)
  suffices |f x| ≤ 0 by exact abs_nonpos_iff.mp this
  apply ge_of_tendsto ht
  filter_upwards [hd M, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (max 1 |x|))] with N hN hn
  obtain ⟨S,hk,hB,hz⟩ := hN
  obtain ⟨hn1,hnx⟩ := max_le_iff.mp hn
  have he : 4 * Real.exp 1 * R * (3*(N:ℝ)) ≤ S.card := by
    rw [hk,Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left hM.le (Nat.cast_nonneg (α := ℝ) N)]
  apply (decay hf ha hr hb (by linarith : |x| ≤ 3*(N:ℝ)) S hB hz he).trans
  calc
    _ ≤ A * (4*(N:ℝ))^3 * (1/2:ℝ)^N := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) ha.le
      · rw [hk]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right N hm)
    _ = _ := by ring

#print axioms decay
#print axioms density_zero
end WindowSampling
