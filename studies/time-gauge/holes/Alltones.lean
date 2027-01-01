import Sifted
import OneTime

/- **All tones of a short piece.** Take a continuous quantity `f` that is zero at the distance `δ` from the middle `m` and beyond, with values in a complete space with lengths and angles. Look at its tones at the equal distances `π / (2 δ)`, one for each whole number. The file proves that the squares of the sizes of these tones have a sum, and that the sum is `4 δ` times the whole of `‖f‖ ^ 2`. So finitely many of the tones never give more than this. The tones are twice as close together as they have to be for a piece of the length `2 δ`. The file does not prove that `f` is the sum of its tones, and it says nothing about quantities that jump or that do not end. -/
namespace Alltones
open Filter Topology MeasureTheory

/-- A sum over all pairs that depends only on the difference is a sum of the sums over the middle pieces. -/
theorem pairs_sum (φ : ℤ → ℝ) (n : ℕ) : ∑ p : Fin n × Fin n, φ ((p.1 : ℤ) - p.2) = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (-(j : ℤ)) j, φ k := by
  have e : ∀ n : ℕ, ∑ p : Fin n × Fin n, φ ((p.1 : ℤ) - p.2) = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, φ ((a : ℤ) - b) := fun n => by
    rw [Fintype.sum_prod_type, Finset.sum_range]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_range]
  rw [e]
  induction n with
  | zero => simp
  | succ n ih =>
    have s : ∀ n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, φ k = ∑ b ∈ Finset.range n, φ ((n : ℤ) - b) + ∑ a ∈ Finset.range n, φ ((a : ℤ) - n) + φ 0 := fun n => by
      have l : ∑ a ∈ Finset.range n, φ ((a : ℤ) - n) = ∑ k ∈ Finset.Ico (-(n : ℤ)) 0, φ k := by
        refine Finset.sum_bij (fun a _ => (a : ℤ) - n) (fun a h => ?_) (fun a _ b _ h => by simpa using h) (fun k h => ?_) fun a _ => rfl
        · rw [Finset.mem_range] at h; rw [Finset.mem_Ico]; dsimp only; omega
        · rw [Finset.mem_Ico] at h
          exact ⟨(k + n).toNat, by rw [Finset.mem_range]; omega, by dsimp only; omega⟩
      have r : ∑ b ∈ Finset.range n, φ ((n : ℤ) - b) = ∑ k ∈ Finset.Ioc (0 : ℤ) n, φ k := by
        refine Finset.sum_bij (fun b _ => (n : ℤ) - b) (fun a h => ?_) (fun a _ b _ h => by simpa using h) (fun k h => ?_) fun a _ => rfl
        · rw [Finset.mem_range] at h; rw [Finset.mem_Ioc]; dsimp only; omega
        · rw [Finset.mem_Ioc] at h
          exact ⟨(n - k).toNat, by rw [Finset.mem_range]; omega, by dsimp only; omega⟩
      have u : Finset.Icc (-(n : ℤ)) n = insert 0 (Finset.Ioc (0 : ℤ) n ∪ Finset.Ico (-(n : ℤ)) 0) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ico]; omega
      have d : Disjoint (Finset.Ioc (0 : ℤ) n) (Finset.Ico (-(n : ℤ)) 0) := by
        rw [Finset.disjoint_left]; intro k h h'; rw [Finset.mem_Ioc] at h; rw [Finset.mem_Ico] at h'; omega
      rw [u, Finset.sum_insert (by simp), Finset.sum_union d, l, r]; ring
    rw [Finset.sum_range_succ (fun j : ℕ => ∑ k ∈ Finset.Icc (-(j : ℤ)) j, φ k), ← ih, s, Finset.sum_range_succ]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, sub_self]
    ring

/-- If the averages of a growing sequence come near to a number, then the sequence stays below this number and comes near to it. -/
theorem growing {s : ℕ → ℝ} (up : Monotone s) {L : ℝ} (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, s j) atTop (𝓝 L)) : (∀ k, s k ≤ L) ∧ Tendsto s atTop (𝓝 L) := by
  have below : ∀ k, s k ≤ L := fun k => by
    have a : Tendsto (fun n : ℕ => s k + (n : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (s j - s k)) atTop (𝓝 (s k + 0 * ∑ j ∈ Finset.range k, (s j - s k))) :=
      tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const _)
    rw [zero_mul, add_zero] at a
    refine le_of_tendsto_of_tendsto a h ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have b : ∑ j ∈ Finset.range k, (s j - s k) ≤ ∑ j ∈ Finset.range n, (s j - s k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ hj => sub_nonneg.2 (up (by simpa using hj))
    have c : ∑ j ∈ Finset.range n, (s j - s k) = ∑ j ∈ Finset.range n, s j - n * s k := by simp
    calc s k + (n : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (s j - s k) ≤ s k + (n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, s j - n * s k) := by rw [← c]; gcongr
      _ = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, s j := by field_simp; ring
  refine ⟨below, tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ (Eventually.of_forall below)⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have b : ∑ j ∈ Finset.range n, s j ≤ n * s n := by
    calc ∑ j ∈ Finset.range n, s j ≤ ∑ _j ∈ Finset.range n, s n := Finset.sum_le_sum fun j hj => up (Finset.mem_range.1 hj).le
      _ = n * s n := by simp
  rw [inv_mul_le_iff₀ n0]
  exact b

/-- If the averages over all pairs of a positive quantity come near to a number, then the quantity has this number as its sum. -/
theorem whole_sum {φ : ℤ → ℝ} (pos : ∀ k, 0 ≤ φ k) {L : ℝ} (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ p : Fin n × Fin n, φ ((p.1 : ℤ) - p.2)) atTop (𝓝 L)) : HasSum φ L := by
  simp only [pairs_sum] at h
  have up : Monotone fun j : ℕ => ∑ k ∈ Finset.Icc (-(j : ℤ)) j, φ k := fun i j hij =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ _ => pos k
  obtain ⟨below, near⟩ := growing up h
  refine hasSum_of_isLUB_of_nonneg _ pos ⟨?_, fun b hb => le_of_tendsto' near fun j => hb ⟨_, rfl⟩⟩
  rintro _ ⟨K, rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => pos k).trans (below (K.sup Int.natAbs))
  have := Finset.le_sup (f := Int.natAbs) hk
  rw [Finset.mem_Icc]
  omega

/-- The integral of a quantity that is zero away from the middle can be taken over the short piece only. -/
theorem short_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {δ m c₀ c₁ : ℝ} (low : c₀ ≤ m - δ) (high : m + δ ≤ c₁) {F : ℝ → E} (Fc : Continuous F) (zero : ∀ c, δ ≤ |c - m| → F c = 0) :
    ∫ c in c₀..c₁, F c = ∫ t in (0 : ℝ)..(2 * δ), F (t + (m - δ)) := by
  have i : ∀ a b, IntervalIntegrable F volume a b := fun a b => Fc.intervalIntegrable a b
  have l : ∫ c in c₀..(m - δ), F c = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun c hc => ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le low] at hc
    exact zero c (by rw [abs_sub_comm]; exact le_trans (by linarith [hc.2]) (le_abs_self _))
  have r : ∫ c in (m + δ)..c₁, F c = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun c hc => ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le high] at hc
    exact zero c (le_trans (by linarith [hc.1]) (le_abs_self _))
  rw [← intervalIntegral.integral_add_adjacent_intervals (i c₀ (m - δ)) (i _ c₁), ← intervalIntegral.integral_add_adjacent_intervals (i (m - δ) (m + δ)) (i _ c₁), l, r, zero_add, add_zero, intervalIntegral.integral_comp_add_right]
  congr 1 <;> ring

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The squares of all the tones of a short piece add up to the whole.** -/
theorem all_tones {δ m c₀ c₁ : ℝ} (δ0 : 0 < δ) (low : c₀ ≤ m - δ) (high : m + δ ≤ c₁) {f : ℝ → W} (fc : Continuous f) (zero : ∀ c, δ ≤ |c - m| → f c = 0) :
    HasSum (fun k : ℤ => ‖∫ c in c₀..c₁, OneTime.turn (-(Real.pi * k / (2 * δ) * c)) • f c‖ ^ 2) (4 * δ * ∫ c in c₀..c₁, ‖f c‖ ^ 2) := by
  have T0 : 0 < 2 * δ := by positivity
  have gc : Continuous fun t => f (t + (m - δ)) := by fun_prop
  have before : ∀ t ≤ 0, f (t + (m - δ)) = 0 := fun t ht => zero _ (by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _))
  have after : ∀ t, 2 * δ ≤ t → f (t + (m - δ)) = 0 := fun t ht => zero _ (le_trans (by linarith) (le_abs_self _))
  have same : ∀ k : ℤ, ‖∫ c in c₀..c₁, OneTime.turn (-(Real.pi * k / (2 * δ) * c)) • f c‖ = ‖Sifted.tone (2 * δ) (fun t => f (t + (m - δ))) (-k / (2 * (2 * δ)))‖ := fun k => by
    have tc : Continuous fun c : ℝ => OneTime.turn (-(Real.pi * k / (2 * δ) * c)) := by unfold OneTime.turn; fun_prop
    rw [short_piece low high (tc.smul fc) fun c hc => by rw [zero c hc, smul_zero]]
    have e : ∀ t : ℝ, OneTime.turn (-(Real.pi * k / (2 * δ) * (t + (m - δ)))) • f (t + (m - δ)) = OneTime.turn (-(Real.pi * k / (2 * δ) * (m - δ))) • Dials.turn (-k / (2 * (2 * δ)) * t) • f (t + (m - δ)) := fun t => by
      have w : Dials.turn (-k / (2 * (2 * δ)) * t) = OneTime.turn (-(Real.pi * k / (2 * δ) * t)) := by
        rw [Dials.turn, OneTime.turn]; congr 1; push_cast; field_simp
      rw [smul_smul, w, ← OneTime.turn_add]; congr 2; ring
    simp only [e]
    rw [intervalIntegral.integral_smul, norm_smul, OneTime.turn_norm, one_mul, Sifted.tone]
  simp only [same]
  refine whole_sum (fun k => by positivity) ?_
  have t := (Sifted.tones_total gc T0 before after).const_mul (2 * (2 * δ))
  rw [short_piece low high (F := fun c => ‖f c‖ ^ 2) (by fun_prop) fun c hc => by simp [zero c hc]]
  rw [show 2 * (2 * δ) = 4 * δ by ring] at t
  refine t.congr fun n => ?_
  have p : ∀ p : Fin n × Fin n, Sifted.pitch (2 * δ) p = -(((p.1 : ℤ) - p.2 : ℤ) : ℝ) / (2 * (2 * δ)) := fun p => by
    rw [Sifted.pitch]; push_cast; ring
  simp only [p]
  rw [← mul_assoc]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · simp
  · field_simp

/-- Finitely many tones of a short piece never give more than the whole. -/
theorem some_tones {δ m c₀ c₁ : ℝ} (δ0 : 0 < δ) (low : c₀ ≤ m - δ) (high : m + δ ≤ c₁) {f : ℝ → W} (fc : Continuous f) (zero : ∀ c, δ ≤ |c - m| → f c = 0) (K : Finset ℤ) :
    ∑ k ∈ K, ‖∫ c in c₀..c₁, OneTime.turn (-(Real.pi * k / (2 * δ) * c)) • f c‖ ^ 2 ≤ 4 * δ * ∫ c in c₀..c₁, ‖f c‖ ^ 2 :=
  sum_le_hasSum K (fun k _ => by positivity) (all_tones δ0 low high fc zero)

#print axioms pairs_sum
#print axioms growing
#print axioms whole_sum
#print axioms short_piece
#print axioms all_tones
#print axioms some_tones
end Alltones
