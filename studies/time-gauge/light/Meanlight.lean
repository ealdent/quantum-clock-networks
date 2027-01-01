import Openlight

/- **Bounds for the light that do not depend on the number of waves or quanta.** The matter and countably many waves act on each other as in `Openfield`. What the waves give to a state is bounded by the mean number of its quanta (`gives_mean`). If every wave has at least the frequency `f₀ > 0`, then below each energy there are only finitely many patterns of quanta (`few_patterns`), as soon as there are only finitely many waves below each frequency. -/
namespace Meanlight
open scoped InnerProductSpace
open ContinuousLinearMap MeasureTheory Stored Waveclocks Truecounts Openfield Openlight

section bound
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {A : κ → W →L[ℂ] W}

/-- **What the waves give is bounded by the mean number of quanta.** `a` is the sum of the squares of the strengths. The bound does not contain the largest allowed number `L` of quanta. -/
theorem gives_mean (hA : Summable fun k => ‖A k‖ ^ 2) {v : Field κ W} (hv : Summable fun n => (total n : ℝ) * ‖v n‖ ^ 2) (L : ℕ) : ‖gives A hA L v‖ ^ 2 ≤ (∑' k, ‖A k‖ ^ 2) * ∑' n, (total n : ℝ) * ‖v n‖ ^ 2 := by
  set a := ∑' k, ‖A k‖ ^ 2 with ha
  have a0 : 0 ≤ a := tsum_nonneg fun _ => sq_nonneg _
  set H : (κ →₀ ℕ) × κ → ℝ := fun p => (p.1 p.2 : ℝ) * ‖v p.1‖ ^ 2 with hH
  have H0 : ∀ p, 0 ≤ H p := fun p => by positivity
  have row : ∀ m, HasSum (fun k => H (m, k)) ((total m : ℝ) * ‖v m‖ ^ 2) := fun m => (total_sum m).mul_right _
  have Hs : Summable H := (summable_prod_of_nonneg H0).mpr ⟨fun m => (row m).summable, by simpa only [(row _).tsum_eq] using hv⟩
  have Ht : ∑' p, H p = ∑' n, (total n : ℝ) * ‖v n‖ ^ 2 := by rw [Hs.tsum_prod, tsum_congr fun m => (row m).tsum_eq]
  set σ : (κ →₀ ℕ) × κ → (κ →₀ ℕ) × κ := fun p => (p.1 + Finsupp.single p.2 1, p.2) with hσ
  have inj : Function.Injective σ := fun p q h => by
    have h2 : p.2 = q.2 := (Prod.ext_iff.mp h).2
    have h1 : p.1 + Finsupp.single p.2 1 = q.1 + Finsupp.single q.2 1 := (Prod.ext_iff.mp h).1
    rw [h2] at h1
    exact Prod.ext (add_right_cancel h1) h2
  have Gs : Summable (H ∘ σ) := Hs.comp_injective inj
  have Gt : ∑' p, H (σ p) ≤ ∑' n, (total n : ℝ) * ‖v n‖ ^ 2 := (tsum_comp_le_tsum_of_inj Hs H0 inj).trans Ht.le
  have Ga := (summable_prod_of_nonneg (f := H ∘ σ) fun p => H0 _).mp Gs
  have each : ∀ n, ‖gives A hA L v n‖ ^ 2 ≤ a * ∑' k, H (σ (n, k)) := fun n => by
    rw [gives_at]
    split_ifs with h
    · refine (schwarz hA (near_adds (size_all v) n) (fun _ => norm_nonneg _) (fun _ => by positivity) (out_size A v n)).2.trans (le_of_eq ?_)
      congr 1
      refine tsum_congr fun k => ?_
      simp only [hH, hσ]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Finsupp.add_apply, Finsupp.single_eq_same]
    · rw [norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg a0 (tsum_nonneg fun k => H0 _)
  have Gm := Ga.2.mul_left a
  rw [← (Cutlight.size_sum (gives A hA L v)).tsum_eq]
  refine ((size_all _).tsum_le_tsum each Gm).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq Gs.tsum_prod.symm) Gt) a0

/-- **What the waves take**, if all patterns of the state have at most `N` quanta. -/
theorem takes_less (hA : Summable fun k => ‖A k‖ ^ 2) {v : Field κ W} {N : ℕ} (hv : few N v = v) (L : ℕ) : ‖adjoint (gives A hA L) v‖ ≤ √(∑' k, ‖A k‖ ^ 2) * √((N : ℝ) + 1) * ‖v‖ := by
  have e : adjoint (gives A hA L) v = adjoint (gives A hA (min (N + 1) L)) v := by rw [← takes_few, ContinuousLinearMap.mul_apply, hv]
  rw [e]
  refine ((adjoint (gives A hA (min (N + 1) L))).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [LinearIsometryEquiv.norm_map]
  refine (gives_norm hA _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  exact_mod_cast min_le_left (N + 1) L

/-- The same for what the waves give. -/
theorem gives_less (hA : Summable fun k => ‖A k‖ ^ 2) {v : Field κ W} {N : ℕ} (hv : few N v = v) (L : ℕ) : ‖gives A hA L v‖ ≤ √(∑' k, ‖A k‖ ^ 2) * √((N : ℝ) + 1) * ‖v‖ := by
  have e : gives A hA L v = gives A hA (min N L) v := by rw [← gives_few, ContinuousLinearMap.mul_apply, hv]
  rw [e]
  refine ((gives A hA (min N L)).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (gives_norm hA _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  have : ((min N L : ℕ) : ℝ) ≤ N := by exact_mod_cast min_le_left N L
  linarith

end bound

section patterns
variable {κ : Type*} {f : κ → ℝ} {f₀ : ℝ}

/-- Each quantum has at least the energy `f₀`. -/
theorem total_energy (low : ∀ k, f₀ ≤ f k) (q : κ →₀ ℕ) : f₀ * total q ≤ energy f q := by
  rw [total, energy, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (low k) (Nat.cast_nonneg _)

theorem energy_pos (f0 : 0 < f₀) (low : ∀ k, f₀ ≤ f k) (q : κ →₀ ℕ) : 0 ≤ energy f q := le_trans (by positivity) (total_energy low q)

/-- The energy of the quanta in one wave is at most the energy of all quanta. -/
theorem one_energy (f0 : 0 < f₀) (low : ∀ k, f₀ ≤ f k) (q : κ →₀ ℕ) (k : κ) : (q k : ℝ) * f k ≤ energy f q := energy_ge (fun k => f0.le.trans (low k)) q k

/-- **Below each energy there are only finitely many patterns of quanta**, if this is true for the single waves. -/
theorem few_patterns (f0 : 0 < f₀) (low : ∀ k, f₀ ≤ f k) (few_ : ∀ x, {k | f k ≤ x}.Finite) (x : ℝ) : {q : κ →₀ ℕ | energy f q ≤ x}.Finite := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_ge (x / f₀)
  haveI := (few_ x).to_subtype
  have inside : ∀ q : κ →₀ ℕ, energy f q ≤ x → (∀ k, q k ≠ 0 → f k ≤ x) ∧ ∀ k, q k ≤ N := fun q hq => by
    constructor
    · intro k hk
      have one : (1 : ℝ) ≤ q k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have := one_energy f0 low q k
      have := mul_le_mul_of_nonneg_right one (f0.le.trans (low k))
      linarith
    · intro k
      have a := (total_energy low q).trans hq
      have b : (total q : ℝ) ≤ N := le_trans (by rwa [le_div_iff₀' f0]) hN
      have c : total q ≤ N := by exact_mod_cast b
      exact (le_total q k).trans c
  refine Set.Finite.of_finite_image (f := fun (q : κ →₀ ℕ) (k : {k | f k ≤ x}) => q k) ((Set.Finite.pi' fun _ => Set.finite_Iic N).subset ?_) fun p hp q hq same => Finsupp.ext fun k => ?_
  · rintro _ ⟨q, hq, rfl⟩ k
    exact (inside q hq).2 k
  · by_cases h : f k ≤ x
    · exact congrFun same ⟨k, h⟩
    · have a : p k = 0 := by_contra fun z => h ((inside p hp).1 k z)
      have b : q k = 0 := by_contra fun z => h ((inside q hq).1 k z)
      rw [a, b]

/-- If all frequencies are positive and only finitely many are below each bound, then there is a smallest one. -/
theorem lowest (pos : ∀ k, 0 < f k) (few_ : ∀ x, {k | f k ≤ x}.Finite) : ∃ f₀, 0 < f₀ ∧ ∀ k, f₀ ≤ f k := by
  rcases isEmpty_or_nonempty κ with none | ⟨⟨k₀⟩⟩
  · exact ⟨1, one_pos, fun k => none.elim k⟩
  · obtain ⟨k, hk, le⟩ := Set.exists_min_image _ f (few_ (f k₀)) ⟨k₀, le_refl (f k₀)⟩
    refine ⟨f k, pos k, fun j => ?_⟩
    by_cases h : f j ≤ f k₀
    · exact le j h
    · exact le_trans hk (not_le.mp h).le

end patterns

#print axioms gives_mean
#print axioms takes_less
#print axioms gives_less
#print axioms total_energy
#print axioms energy_pos
#print axioms one_energy
#print axioms few_patterns
#print axioms lowest
end Meanlight
