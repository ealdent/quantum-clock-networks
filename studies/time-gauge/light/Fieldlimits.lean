import Meanlight

/- **A limit for states of a field with infinitely many waves.** `settles` is about a sequence of states of the length one. Their mean energies have a common bound, below each energy there are only finitely many patterns of quanta, and the matter has finitely many independent states. Then a part of the sequence has a limit in the full sense of lengths. So the limit has the length one as well, and nothing is lost to waves of high frequency or to large numbers of quanta. -/
namespace Fieldlimits
open ContinuousLinearMap Filter Topology Stored Waveclocks Truecounts Openfield Openlight

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A state is small if it is small at the patterns in `F` and if its mean energy is small in comparison with the energies `x` outside of `F`. -/
theorem far {e : (κ →₀ ℕ) → ℝ} (e0 : ∀ q, 0 ≤ e q) {x : ℝ} (x0 : 0 < x) {F : Finset (κ →₀ ℕ)} (hF : ∀ q ∉ F, x ≤ e q) {v : Field κ W} {C : ℝ} (hv : Summable fun q => e q * ‖v q‖ ^ 2) (mean : ∑' q, e q * ‖v q‖ ^ 2 ≤ C) : ‖v‖ ^ 2 ≤ ∑ q ∈ F, ‖v q‖ ^ 2 + C / x := by
  classical
  have s : HasSum (fun q => if q ∈ F then ‖v q‖ ^ 2 else 0) (∑ q ∈ F, ‖v q‖ ^ 2) := by
    have : HasSum (fun q => if q ∈ F then ‖v q‖ ^ 2 else 0) (∑ q ∈ F, if q ∈ F then ‖v q‖ ^ 2 else 0) := hasSum_sum_of_ne_finset_zero fun q hq => if_neg hq
    rwa [Finset.sum_congr rfl fun q hq => if_pos hq] at this
  have t := s.add (hv.hasSum.div_const x)
  refine (hasSum_le (fun q => ?_) (Cutlight.size_sum v) t).trans (by gcongr)
  have p : 0 ≤ e q * ‖v q‖ ^ 2 / x := div_nonneg (mul_nonneg (e0 q) (sq_nonneg _)) x0.le
  split_ifs with hq
  · linarith
  · rw [zero_add, le_div_iff₀ x0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hF q hq) (sq_nonneg _)

theorem apart_square {V : Type*} [SeminormedAddCommGroup V] (a b : V) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have k := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- **A part of the sequence has a limit.** The numbers `E j` stay near `E₀` and are taken along. -/
theorem settles [CompleteSpace W] [FiniteDimensional ℂ W] {e : (κ →₀ ℕ) → ℝ} (e0 : ∀ q, 0 ≤ e q) (few_ : ∀ x, {q | e q ≤ x}.Finite) {u : ℕ → Field κ W} {E : ℕ → ℝ} {E₀ B C : ℝ} (one : ∀ j, ‖u j‖ = 1) (adds : ∀ j, Summable fun q => e q * ‖u j q‖ ^ 2) (mean : ∀ j, ∑' q, e q * ‖u j q‖ ^ 2 ≤ C) (near : ∀ j, |E j - E₀| ≤ B) :
    ∃ (s : ℕ → ℕ) (v : Field κ W) (E' : ℝ), StrictMono s ∧ Tendsto (fun k => u (s k)) atTop (𝓝 v) ∧ Tendsto (fun k => E (s k)) atTop (𝓝 E') := by
  classical
  haveI := FiniteDimensional.proper ℂ W
  have C0 : 0 ≤ C := (tsum_nonneg fun q => mul_nonneg (e0 q) (sq_nonneg _)).trans (mean 0)
  have comp : IsCompact ((Set.univ.pi fun _ : κ →₀ ℕ => Metric.closedBall (0 : W) 1) ×ˢ Metric.closedBall E₀ B) := (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have short : ∀ j q, ‖u j q‖ ≤ 1 := fun j q => by
    have k := (size_all (u j)).le_tsum q fun _ _ => sq_nonneg _
    rw [(Cutlight.size_sum (u j)).tsum_eq, one, one_pow] at k
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp k
  obtain ⟨⟨p, E'⟩, -, s, mono, lim⟩ := comp.tendsto_subseq (x := fun j => ((fun q => u j q), E j)) fun j => ⟨fun q _ => mem_closedBall_zero_iff.mpr (short j q), by rw [mem_closedBall_iff_norm, Real.norm_eq_abs]; exact near j⟩
  have l1 : ∀ q, Tendsto (fun k => u (s k) q) atTop (𝓝 (p q)) := fun q => ((continuous_apply q).tendsto _).comp ((continuous_fst.tendsto _).comp lim)
  have l2 : Tendsto (fun k => E (s k)) atTop (𝓝 E') := (continuous_snd.tendsto _).comp lim
  have cauchy : CauchySeq fun k => u (s k) := by
    rw [Metric.cauchySeq_iff]
    intro ε ε0
    set x := 16 * (C + 1) / ε ^ 2 with hx
    have x0 : 0 < x := by positivity
    set F := (few_ x).toFinset with hF
    have outside : ∀ q ∉ F, x ≤ e q := fun q hq => by
      rw [hF, Set.Finite.mem_toFinset] at hq
      exact (not_le.mp hq).le
    have part : Tendsto (fun k => ∑ q ∈ F, ‖u (s k) q - p q‖ ^ 2) atTop (𝓝 0) := by
      have := tendsto_finset_sum F fun q _ => (((l1 q).sub_const (p q)).norm.pow 2)
      simpa using this
    obtain ⟨N, hN⟩ := eventually_atTop.mp (part.eventually_lt_const (by positivity : 0 < ε ^ 2 / 16))
    refine ⟨N, fun i hi j hj => ?_⟩
    have le : ∀ q, e q * ‖(u (s i) - u (s j)) q‖ ^ 2 ≤ 2 * (e q * ‖u (s i) q‖ ^ 2) + 2 * (e q * ‖u (s j) q‖ ^ 2) := fun q => by
      rw [at_sub]
      have := mul_le_mul_of_nonneg_left (apart_square (u (s i) q) (u (s j) q)) (e0 q)
      linarith
    have sums := ((adds (s i)).mul_left 2).add ((adds (s j)).mul_left 2)
    have d := sums.of_nonneg_of_le (fun q => mul_nonneg (e0 q) (sq_nonneg _)) le
    have m : ∑' q, e q * ‖(u (s i) - u (s j)) q‖ ^ 2 ≤ 4 * C := by
      refine (d.tsum_le_tsum le sums).trans ?_
      rw [((adds (s i)).mul_left 2).tsum_add ((adds (s j)).mul_left 2), tsum_mul_left, tsum_mul_left]
      linarith [mean (s i), mean (s j)]
    have k := far e0 x0 outside d m
    have inner_ : ∑ q ∈ F, ‖(u (s i) - u (s j)) q‖ ^ 2 ≤ 2 * ∑ q ∈ F, ‖u (s i) q - p q‖ ^ 2 + 2 * ∑ q ∈ F, ‖u (s j) q - p q‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [at_sub, ← sub_sub_sub_cancel_right (u (s i) q) (u (s j) q) (p q)]
      exact apart_square _ _
    have tail : 4 * C / x ≤ ε ^ 2 / 4 := by
      rw [div_le_iff₀ x0, hx]
      have : ε ^ 2 / 4 * (16 * (C + 1) / ε ^ 2) = 4 * (C + 1) := by field_simp; ring
      linarith
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 ε0.le ?_
    have := hN i hi
    have := hN j hj
    have : 0 < ε ^ 2 := by positivity
    linarith
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete cauchy
  exact ⟨s, v, E', mono, hv, l2⟩

#print axioms far
#print axioms apart_square
#print axioms settles
end Fieldlimits
