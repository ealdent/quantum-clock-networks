import GowdyBinaryBase

/-! # Almost sure convergence on squares and interpolation of the binary record -/

noncomputable section
namespace ADM.Gowdy.Binary
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

private theorem sum_sign_le (f : ℕ → Bool) (s : Finset ℕ) :
    |∑ i ∈ s, sign (f i)| ≤ (s.card : ℝ) := by
  have h (i : ℕ) : |sign (f i)| = 1 := by simp [sign,apply_ite abs]
  simpa only [h, Finset.sum_const, nsmul_eq_mul, mul_one] using
    Finset.abs_sum_le_sum_abs (fun i => sign (f i)) s

private theorem read_gap (f : ℕ → Bool) {m N : ℕ} (hm : 0 < m) (hle : m ≤ N) :
    |read (N := N) (fun i => f i.val) - read (N := m) (fun i => f i.val)| ≤
      2 * ((N:ℝ) - m) / N := by
  let S (n : ℕ) := ∑ i ∈ Finset.range n, sign (f i)
  have hN : 0 < (N:ℝ) := by exact_mod_cast hm.trans_le hle
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have ht : (m:ℝ) ≤ N := by exact_mod_cast hle
  have h₁ : |S N - S m| ≤ (N:ℝ) - m := by
    simpa only [Finset.sum_Ico_eq_sub _ hle,Nat.card_Ico,Nat.cast_sub hle,S] using
      sum_sign_le f (Finset.Ico m N)
  have h₂ : |S m / m| ≤ 1 := by
    rw [abs_div,abs_of_pos hm',div_le_iff₀ hm',one_mul]
    simpa only [Finset.card_range,S] using sum_sign_le f (Finset.range m)
  have hs (n : ℕ) : read (N := n) (fun i => f i.val) = S n / n := by
    rw [read,score,Fin.sum_univ_eq_sum_range (fun i => sign (f i)) n]
  rw [hs, hs, show S N / N - S m / m =
    (S N - S m - ((N:ℝ) - m) * (S m / m)) / N by field_simp; ring,
    abs_div,abs_of_pos hN]
  apply div_le_div_of_nonneg_right _ hN.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht)]

/-- In the gap after a square the extra signs and change of denominator
each cost at most twice the reciprocal of the integer square root. -/
theorem read_gap_sq (f : ℕ → Bool) (N : ℕ) (hN : 0 < N) :
    |read (N := N) (fun i => f i.val) - read (N := N.sqrt^2) (fun i => f i.val)| ≤
      4 / (N.sqrt:ℝ) := by
  have hs : 0 < N.sqrt := Nat.le_sqrt.mpr hN
  have hl : (N.sqrt:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hu : (N:ℝ) ≤ (N.sqrt:ℝ)*(N.sqrt:ℝ) + N.sqrt + N.sqrt := by
    exact_mod_cast Nat.sqrt_le_add N
  refine (read_gap f (pow_pos hs 2) (Nat.sqrt_le' N)).trans ?_
  rw [Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hl, mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) N.sqrt)]

theorem read_limit_of_sq {f : ℕ → Bool} {r : ℝ}
    (h : Tendsto (fun m : ℕ => read (N := m^2) (fun i => f i.val)) atTop (𝓝 r)) :
    Tendsto (fun N : ℕ => read (N := N) (fun i => f i.val)) atTop (𝓝 r) := by
  have ht : Tendsto Nat.sqrt atTop atTop := by
    exact tendsto_atTop.mpr fun b => (eventually_ge_atTop (b*b)).mono fun _ => Nat.le_sqrt.mpr
  let R (N : ℕ) := read (N := N) (fun i => f i.val)
  have he : Tendsto (fun N : ℕ => R N - R (N.sqrt^2)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ((eventually_gt_atTop 0).mono fun N hN => read_gap_sq f N hN)
      ((tendsto_natCast_atTop_atTop.comp ht).const_div_atTop 4)
  have hd : Tendsto (fun N : ℕ => R (N.sqrt^2)) atTop (𝓝 r) := h.comp ht
  simpa only [sub_add_cancel,zero_add] using he.add hd

/-- A summable tail of second moments on square indices suffices.
No independence, uniform bound on the observations or finiteness of the
underlying measure is needed. -/
theorem ae_of_sq_moment {α : Type} [MeasurableSpace α] {μ : Measure α}
    {X : ℕ → α → ℝ} {r C : ℝ} (hm : ∀ n, Measurable (X n))
    (hh : ∀ᶠ m : ℕ in atTop, Integrable (fun x => (X (m^2) x - r)^2) μ ∧
      (∫ x, (X (m^2) x - r)^2 ∂μ) ≤ C / (m:ℝ)^2) :
    ∀ᵐ x ∂μ, Tendsto (fun m : ℕ => X (m^2) x) atTop (𝓝 r) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hh
  let Y (n : ℕ) (x : α) := (X ((n+k)^2) x - r)^2
  have hi (n : ℕ) : Integrable (Y n) μ := (hk (n+k) (Nat.le_add_left k n)).1
  have hn (n : ℕ) (x : α) : 0 ≤ Y n x := sq_nonneg _
  have hp (n : ℕ) : 0 ≤ ∫ x, Y n x ∂μ := integral_nonneg (hn n)
  have hs : Summable (fun n => ∫ x, Y n x ∂μ) := by
    have hu : Summable (fun n : ℕ => C / (n:ℝ)^2) := by
      simpa only [mul_one_div] using
        ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left C
    exact Summable.of_nonneg_of_le hp (fun n => (hk (n+k) (Nat.le_add_left k n)).2)
      ((summable_nat_add_iff k).mpr hu)
  let Z (n : ℕ) (x : α) := ENNReal.ofReal (Y n x)
  have hz (n : ℕ) : Measurable (Z n) :=
    (((hm ((n+k)^2)).sub measurable_const).pow_const 2).ennreal_ofReal
  have hfin : (∫⁻ x, ∑' n, Z n x ∂μ) ≠ ⊤ := by
    have he (n : ℕ) : (∫⁻ x, Z n x ∂μ) = ENNReal.ofReal (∫ x, Y n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))).symm
    rw [lintegral_tsum (fun n => (hz n).aemeasurable)]
    simp only [he, ← ENNReal.ofReal_tsum_of_nonneg hp hs, ne_eq, ENNReal.ofReal_ne_top,
      not_false_eq_true]
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hz) hfin] with x hx
  have hsum : Summable (fun n => Y n x) := by
    simpa only [Z, ENNReal.toReal_ofReal (hn _ x)] using ENNReal.summable_toReal hx.ne
  apply (tendsto_add_atTop_iff_nat k).mp
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Y,Real.dist_eq,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using
    hsum.tendsto_atTop_zero.sqrt

#print axioms ae_of_sq_moment
#print axioms read_gap_sq
#print axioms read_limit_of_sq

end ADM.Gowdy.Binary
