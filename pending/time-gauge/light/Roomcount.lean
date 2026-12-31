import Counters
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/- **How many unchanging states have enough quanta.** Patterns of quanta are points with whole coordinates in a space with one direction for each wave. The number of patterns up to an energy is compared with a volume. The result: in a room with finitely many waves nearly all states that never change have as many quanta in each wave as one likes, up to a high energy. -/
namespace Roomcount
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Within Unfolds Matched Stored Waveclocks Allwaves Frequent Overtones Travels ContinuousLinearMap Anyroom
open Counters

section count
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ℝ} {E : ℝ}
open Finset MeasureTheory
open scoped Pointwise ENNReal

/-- The patterns of quanta with an energy of at most `E`. -/
noncomputable def under (f : κ → ℝ) (E : ℝ) : Finset (κ → ℕ) := {n ∈ Fintype.piFinset fun k => range (⌊E / f k⌋₊ + 1) | ∑ k, f k * n k ≤ E}

theorem mem_under (pos : ∀ k, 0 < f k) {n : κ → ℕ} : n ∈ under f E ↔ ∑ k, f k * n k ≤ E := by
  rw [under, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun k => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), h⟩⟩
  have a := single_le_sum (f := fun k => f k * n k) (fun k _ => mul_nonneg (pos k).le (Nat.cast_nonneg _)) (mem_univ k)
  rw [le_div_iff₀ (pos k), mul_comm]
  exact a.trans h

/-- All points with coordinates that are not negative and with an energy of at most `E`. The coordinates need not be whole numbers. -/
def solid (f : κ → ℝ) (E : ℝ) : Set (κ → ℝ) := {x | (∀ k, 0 ≤ x k) ∧ ∑ k, f k * x k ≤ E}

/-- The cube of the size one above a pattern. -/
def cube (n : κ → ℕ) : Set (κ → ℝ) := Set.pi Set.univ fun k => Set.Ico (n k : ℝ) (n k + 1)

omit [DecidableEq κ] in
theorem cube_one (n : κ → ℕ) : volume (cube n) = 1 := by
  rw [cube, Real.volume_pi_Ico]
  simp

omit [Fintype κ] [DecidableEq κ] in
theorem cube_floor {n : κ → ℕ} {x : κ → ℝ} (h : x ∈ cube n) (k : κ) : ⌊x k⌋₊ = n k := (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans (h k trivial).1)).mpr (h k trivial)

theorem inside (pos : ∀ k, 0 < f k) : volume (solid f E) ≤ (#(under f E) : ℝ≥0∞) := by
  have sub : solid f E ⊆ ⋃ n ∈ under f E, cube n := fun x hx => by
    refine Set.mem_iUnion₂.mpr ⟨fun k => ⌊x k⌋₊, (mem_under pos).mpr ?_, fun k _ => ⟨Nat.floor_le (hx.1 k), Nat.lt_floor_add_one _⟩⟩
    exact (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (Nat.floor_le (hx.1 k)) (pos k).le).trans hx.2
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp [cube_one]

theorem outside (pos : ∀ k, 0 < f k) : (#(under f E) : ℝ≥0∞) ≤ volume (solid f (E + ∑ k, f k)) := by
  have dis : (under f E : Set (κ → ℕ)).PairwiseDisjoint cube := fun n _ m _ nm => Set.disjoint_left.mpr fun x hx hy => nm (funext fun k => (cube_floor hx k).symm.trans (cube_floor hy k))
  have e : volume (⋃ n ∈ under f E, cube n) = (#(under f E) : ℝ≥0∞) := by
    rw [measure_biUnion_finset dis fun n _ => MeasurableSet.univ_pi fun k => measurableSet_Ico]
    simp [cube_one]
  rw [← e]
  refine measure_mono (Set.iUnion₂_subset fun n hn x hx => ⟨fun k => (Nat.cast_nonneg _).trans (hx k trivial).1, ?_⟩)
  have h := (mem_under pos).mp hn
  calc ∑ k, f k * x k ≤ ∑ k, f k * (n k + 1) := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hx k trivial).2.le (pos k).le
    _ = ∑ k, f k * n k + ∑ k, f k := by rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
    _ ≤ _ := by linarith

omit [DecidableEq κ] in
theorem scaled {c : ℝ} (c0 : 0 < c) : volume (solid f (c * E)) = ENNReal.ofReal (c ^ Fintype.card κ) * volume (solid f E) := by
  have e : solid f (c * E) = c • solid f E := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ c0.ne']
    refine and_congr (forall_congr' fun k => ?_) ?_
    · show 0 ≤ x k ↔ 0 ≤ c⁻¹ * x k
      exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr c0)).symm
    · show _ ↔ ∑ k, f k * (c⁻¹ * x k) ≤ E
      have : ∑ k, f k * (c⁻¹ * x k) = c⁻¹ * ∑ k, f k * x k := by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      rw [this, inv_mul_le_iff₀ c0]
  rw [e, Measure.addHaar_smul, abs_of_nonneg (by positivity), Module.finrank_fintype_fun_eq_card]

/-- **With a little less energy there are nearly as many patterns.** The number of patterns with the energy up to `E'` is at least `(E' / (E + F)) ^ d` times the number with the energy up to `E`. Here `F` is the sum of all `d` frequencies. -/
theorem fewer (pos : ∀ k, 0 < f k) (E0 : 0 < E) {E' : ℝ} (E1 : 0 < E') : (E' / (E + ∑ k, f k)) ^ Fintype.card κ * #(under f E) ≤ #(under f E') := by
  have F0 : 0 ≤ ∑ k, f k := sum_nonneg fun k _ => (pos k).le
  have p : 0 < E + ∑ k, f k := by linarith
  have c0 : 0 < E' / (E + ∑ k, f k) := div_pos E1 p
  have h : ENNReal.ofReal ((E' / (E + ∑ k, f k)) ^ Fintype.card κ) * (#(under f E) : ℝ≥0∞) ≤ (#(under f E') : ℝ≥0∞) := by
    refine (mul_le_mul_left' (outside pos) _).trans ?_
    rw [← scaled c0, div_mul_cancel₀ _ p.ne']
    exact inside pos
  have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast, ENNReal.toReal_natCast] at this

/-- **Few patterns lack quanta.** The share of the patterns with an energy up to `E` that have fewer than `L` quanta in one of the waves of `s` is at most `d` times the energy of these quanta and of one quantum in each wave, divided by the energy. -/
theorem lacking (pos : ∀ k, 0 < f k) (E0 : 0 < E) (s : Finset κ) (L : ℕ) : (#{n ∈ under f E | ∃ k ∈ s, n k < L} : ℝ) ≤ Fintype.card κ * (L * ∑ k ∈ s, f k + ∑ k, f k) / (E + ∑ k, f k) * #(under f E) := by
  have F0 : 0 ≤ ∑ k, f k := sum_nonneg fun k _ => (pos k).le
  have p : 0 < E + ∑ k, f k := by linarith
  set δ := L * ∑ k ∈ s, f k with hδ
  have d0 : 0 ≤ δ := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun k _ => (pos k).le)
  have q : ∑ k, f k * ((if k ∈ s then L else 0 : ℕ) : ℝ) = δ := by
    rw [hδ, mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ s)]
    rw [sum_congr rfl fun k hk => by rw [if_pos (mem_filter.mp hk).2, mul_comm], sum_congr (s₁ := univ.filter fun k => ¬ k ∈ s) rfl fun k hk => by rw [if_neg (mem_filter.mp hk).2, Nat.cast_zero, mul_zero]]
    simp
  have rich : #(under f (E - δ)) ≤ #{n ∈ under f E | ¬ ∃ k ∈ s, n k < L} := by
    refine card_le_card_of_injOn (fun n k => n k + if k ∈ s then L else 0) (fun n hn => ?_) fun n _ m _ e => funext fun k => Nat.add_right_cancel (congrFun e k)
    have h := (mem_under pos).mp (mem_coe.mp hn)
    refine mem_coe.mpr (mem_filter.mpr ⟨(mem_under pos).mpr ?_, ?_⟩)
    · simp only [Nat.cast_add, mul_add, sum_add_distrib]
      rw [q]
      linarith
    · push_neg
      intro k hk
      show L ≤ n k + if k ∈ s then L else 0
      rw [if_pos hk]
      exact Nat.le_add_left _ _
  have both := filter_card_add_filter_neg_card_eq_card (s := under f E) fun n => ∃ k ∈ s, n k < L
  have split : (#{n ∈ under f E | ∃ k ∈ s, n k < L} : ℝ) ≤ #(under f E) - #(under f (E - δ)) := by
    have a : (#(under f (E - δ)) : ℝ) ≤ #{n ∈ under f E | ¬ ∃ k ∈ s, n k < L} := by exact_mod_cast rich
    have b : (#{n ∈ under f E | ∃ k ∈ s, n k < L} : ℝ) + #{n ∈ under f E | ¬ ∃ k ∈ s, n k < L} = #(under f E) := by exact_mod_cast both
    linarith
  have N0 : (0 : ℝ) ≤ #(under f E) := Nat.cast_nonneg _
  rcases lt_or_ge 0 (E - δ) with h | h
  · have a := fewer pos E0 h
    have e : (E - δ) / (E + ∑ k, f k) = 1 + -((δ + ∑ k, f k) / (E + ∑ k, f k)) := by field_simp; ring
    have t : (δ + ∑ k, f k) / (E + ∑ k, f k) ≤ 1 := (div_le_one p).mpr (by linarith)
    have b := one_add_mul_le_pow (a := -((δ + ∑ k, f k) / (E + ∑ k, f k))) (by linarith) (Fintype.card κ)
    rw [← e] at b
    have c := mul_le_mul_of_nonneg_right b N0
    rw [mul_div_assoc]
    linarith
  · have some : Nonempty κ := by
      by_contra no
      rw [not_nonempty_iff] at no
      have : δ = 0 := by rw [hδ, Finset.eq_empty_of_isEmpty s, sum_empty, mul_zero]
      linarith
    have d1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
    have t : 1 ≤ (δ + ∑ k, f k) / (E + ∑ k, f k) := (one_le_div p).mpr (by linarith)
    have u : 1 ≤ Fintype.card κ * (δ + ∑ k, f k) / (E + ∑ k, f k) := by rw [mul_div_assoc]; nlinarith
    have v : (0 : ℝ) ≤ #(under f (E - δ)) := Nat.cast_nonneg _
    nlinarith

/-- The energies of the patterns, up to `E`. -/
noncomputable def levels (f : κ → ℝ) (E : ℝ) : Finset ℝ := (under f E).image fun n => ∑ k, f k * n k

/-- For a field alone, the number of independent states with one energy is the number of patterns with it. -/
theorem level (pos : ∀ k, 0 < f k) {e : ℝ} (le : e ≤ E) : states (alone f) e = #{n ∈ under f E | ∑ k, f k * n k = e} := by
  have := (as_patterns (w := f) (E := e) (({n ∈ under f E | ∑ k, f k * n k = e} : Finset (κ → ℕ)).map Finsupp.equivFunOnFinite.symm.toEmbedding) fun n => by
    have en : energy f n = ∑ k, f k * n k := by
      rw [energy, Finsupp.sum_fintype _ _ fun i => by simp]
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [mem_map_equiv, mem_filter, mem_under pos, en]
    exact ⟨fun h => h.2, fun h => ⟨h.trans_le le, h⟩⟩).2
  rwa [card_map] at this

/-- The states that are lost if the energy of `L` quanta in each wave of `s` is taken away are the patterns that lack one of these quanta. -/
theorem lost (pos : ∀ k, 0 < f k) (s : Finset κ) (L : ℕ) {e : ℝ} (le : e ≤ E) : states (alone f) e - states (alone f) (e - L * ∑ k ∈ s, f k) = #{n ∈ under f E | ∑ k, f k * n k = e ∧ ∃ k ∈ s, n k < L} := by
  have d0 : 0 ≤ L * ∑ k ∈ s, f k := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun k _ => (pos k).le)
  have q : ∑ k, f k * ((if k ∈ s then L else 0 : ℕ) : ℝ) = L * ∑ k ∈ s, f k := by
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ s)]
    rw [sum_congr rfl fun k hk => by rw [if_pos (mem_filter.mp hk).2, mul_comm], sum_congr (s₁ := univ.filter fun k => ¬ k ∈ s) rfl fun k hk => by rw [if_neg (mem_filter.mp hk).2, Nat.cast_zero, mul_zero]]
    simp
  have rest : #{n ∈ under f E | ∑ k, f k * n k = e - L * ∑ k ∈ s, f k} = #{n ∈ under f E | ∑ k, f k * n k = e ∧ ¬ ∃ k ∈ s, n k < L} := by
    refine card_bij' (fun n _ k => n k + if k ∈ s then L else 0) (fun n _ k => n k - if k ∈ s then L else 0) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨-, h2⟩ := mem_filter.mp hn
      have h : ∑ k, f k * ((n k + if k ∈ s then L else 0 : ℕ) : ℝ) = e := by
        simp only [Nat.cast_add, mul_add, sum_add_distrib]
        rw [q, h2, sub_add_cancel]
      refine mem_filter.mpr ⟨(mem_under pos).mpr (h.trans_le le), h, ?_⟩
      push_neg
      intro k hk
      show L ≤ n k + if k ∈ s then L else 0
      rw [if_pos hk]
      exact Nat.le_add_left _ _
    · intro n hn
      obtain ⟨-, h2, h3⟩ := mem_filter.mp hn
      push_neg at h3
      have h : ∑ k, f k * ((n k - if k ∈ s then L else 0 : ℕ) : ℝ) = e - L * ∑ k ∈ s, f k := by
        rw [← h2, ← q, ← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [Nat.cast_sub, mul_sub]
        split_ifs with hk
        · exact h3 k hk
        · exact Nat.zero_le _
      exact mem_filter.mpr ⟨(mem_under pos).mpr (h.trans_le ((sub_le_self _ d0).trans le)), h⟩
    · intro n _
      funext k
      exact Nat.add_sub_cancel _ _
    · intro n hn
      obtain ⟨-, -, h3⟩ := mem_filter.mp hn
      push_neg at h3
      funext k
      refine Nat.sub_add_cancel ?_
      split_ifs with hk
      · exact h3 k hk
      · exact Nat.zero_le _
  have both := filter_card_add_filter_neg_card_eq_card (s := {n ∈ under f E | ∑ k, f k * n k = e}) fun n => ∃ k ∈ s, n k < L
  rw [filter_filter, filter_filter] at both
  rw [level pos le, level pos ((sub_le_self _ d0).trans le), rest, ← both]
  push_cast
  ring

/-- **In a room of any shape, light moves in nearly every state that never changes.** The room has `d` waves, with any positive frequencies `f k`, and there is nothing else in the universe. A state that never changes has one energy. Take all energies up to `E`, each with the number of its independent states as its weight. For each energy take all states of length one, and the share of them in which counters do not find a randomly chosen moving wave, for lists of at most `N` counts and with the error `x + 4 ε`. The average of these shares is at most `d (N F' + F) / ((E + F) ε ^ 2)`. Here `F` is the sum of all frequencies, and `F'` the sum for the waves in `s`. So it goes to zero if `E` goes up. -/
theorem nearly_every (V : Type*) [AddCommGroup V] [Module ℂ V] (pos : ∀ k, 0 < f k) (E0 : 0 < E) (s : Finset κ) [∀ e, FiniteDimensional ℂ (shell (alone f) e)] {Ψ : ∀ e, shell (alone f) e} (one : ∀ e ∈ levels f E, ‖Ψ e‖ = 1) (N : ℕ) {ε : ℝ} (e0 : 0 < ε) {x : ℝ} (x0 : 0 < x) :
    ∑ e ∈ levels f E, states (alone f) e * share (Ψ e) (fun v => ¬ Seen (W := ℂ) V f s N v (x + 4 * ε)) ≤
      Fintype.card κ * (N * ∑ k ∈ s, f k + ∑ k, f k) / ((E + ∑ k, f k) * ε ^ 2) * ∑ e ∈ levels f E, states (alone f) e := by
  have le : ∀ e ∈ levels f E, e ≤ E := fun e he => by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp he
    exact (mem_under pos).mp hn
  have each : ∀ e ∈ levels f E, states (alone f) e * share (Ψ e) (fun v => ¬ Seen (W := ℂ) V f s N v (x + 4 * ε)) ≤ #{n ∈ {n ∈ under f E | ∃ k ∈ s, n k < N} | ∑ k, f k * n k = e} / ε ^ 2 := fun e he => by
    have p : 0 < states (alone f) e := by
      obtain ⟨n, hn, h⟩ := mem_image.mp he
      rw [level pos (le e he)]
      exact_mod_cast card_pos.mpr ⟨n, mem_filter.mpr ⟨hn, h⟩⟩
    refine (mul_le_mul_of_nonneg_left (exceptions (W := ℂ) (f := f) V (fun _ => LinearIsometryEquiv.refl ℂ ℂ) s (one e he) N e0 x0) p.le).trans_eq ?_
    rw [← mul_div_assoc, mul_sub, mul_one, mul_div_cancel₀ _ p.ne', lost pos s N (le e he), filter_filter]
    simp only [and_comm]
  refine (sum_le_sum each).trans ?_
  have whole : ∑ e ∈ levels f E, states (alone f) e = #(under f E) := by
    rw [card_eq_sum_card_image fun n => ∑ k, f k * n k, Nat.cast_sum]
    exact sum_congr rfl fun e he => level pos (le e he)
  have part : ∑ e ∈ levels f E, (#{n ∈ {n ∈ under f E | ∃ k ∈ s, n k < N} | ∑ k, f k * n k = e} : ℝ) = #{n ∈ under f E | ∃ k ∈ s, n k < N} := by
    rw [card_eq_sum_card_fiberwise (f := fun n => ∑ k, f k * n k) (t := levels f E) fun n hn => mem_image_of_mem _ (mem_filter.mp hn).1, Nat.cast_sum]
  rw [← sum_div, part, whole]
  refine (div_le_div_of_nonneg_right (lacking pos E0 s N) (sq_nonneg ε)).trans_eq ?_
  rw [mul_div_right_comm, div_div]

end count

#print axioms mem_under
#print axioms cube_one
#print axioms cube_floor
#print axioms inside
#print axioms outside
#print axioms scaled
#print axioms fewer
#print axioms lacking
#print axioms level
#print axioms lost
#print axioms nearly_every
end Roomcount
