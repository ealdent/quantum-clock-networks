import Strongstate

/- **More waves that stay empty, for light with many waves.** `Morewaves` does this for one wave. A state of matter and the waves of a finite set `s` is put into a field with any other waves, which are empty (`lay`). If the state never changes, it never changes there either (`more_rests`). The chance of every property of the quanta in `s` is the same (`lay_chance`). A constant energy `e` of the matter is allowed as well. -/
namespace Manylaid
open scoped InnerProductSpace
open MeasureTheory
open OneTime Inlight ContinuousLinearMap Stored Waveclocks Travels Truecounts Truelight
open Morewaves (pick lay_at lay_none lay_norm carried)

variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {s : Finset κ}

/-- The quanta of the waves of `s`, as quanta of the whole field. -/
noncomputable def there (s : Finset κ) (m : s →₀ ℕ) : κ →₀ ℕ := m.mapDomain Subtype.val

omit [Countable κ] in
theorem there_inj (s : Finset κ) : Function.Injective (there s) := Finsupp.mapDomain_injective Subtype.val_injective

omit [Countable κ] in
theorem there_at (m : s →₀ ℕ) (k : s) : there s m k = m k := Finsupp.mapDomain_apply Subtype.val_injective m k

omit [Countable κ] in
theorem there_out (m : s →₀ ℕ) {k : κ} (hk : k ∉ s) : there s m k = 0 := Finsupp.mapDomain_notin_range m k (by simpa using hk)

omit [Countable κ] in
theorem there_add (m : s →₀ ℕ) (k : s) (i : ℕ) : there s (m + Finsupp.single k i) = there s m + Finsupp.single (k : κ) i := by rw [there, there, Finsupp.mapDomain_add, Finsupp.mapDomain_single]

omit [Countable κ] in
theorem there_energy (f : κ → ℝ) (m : s →₀ ℕ) : energy f (there s m) = energy (fun k : s => f k) m :=
  Finsupp.sum_mapDomain_index (by simp) fun k a b => by push_cast; ring

omit [Countable κ] in
/-- A pattern comes from `s` if the other waves are empty. -/
theorem there_of {n : κ →₀ ℕ} (h : ∀ k, k ∉ s → n k = 0) : ∃ m, there s m = n := ⟨n.comapDomain Subtype.val Subtype.val_injective.injOn, Finsupp.ext fun k => by
  by_cases hk : k ∈ s
  · exact there_at _ ⟨k, hk⟩
  · rw [there_out _ hk, h k hk]⟩

omit [Countable κ] in
/-- One quantum more in a wave of `s` does not fill another wave. -/
theorem there_not {n : κ →₀ ℕ} (h : ∀ m, there s m ≠ n) (k : s) (i : ℕ) (m : s →₀ ℕ) : there s m ≠ n + Finsupp.single (k : κ) i := fun e => by
  classical
  obtain ⟨m', hm'⟩ := there_of (s := s) (n := n) fun j hj => by
    have := DFunLike.congr_fun e j
    rw [there_out _ hj, Finsupp.add_apply] at this
    omega
  exact h m' hm'

/-- **The state with further waves**, which are empty. -/
noncomputable def lay (s : Finset κ) : Field s Q →L[ℂ] Field κ Q := adjoint (pick (there s) (there_inj s))

theorem lay_there (v : Field s Q) (m : s →₀ ℕ) : lay s v (there s m) = v m := lay_at _ v m

theorem lay_else (v : Field s Q) {n : κ →₀ ℕ} (h : ∀ m, there s m ≠ n) : lay s v n = 0 := lay_none _ v h

theorem lay_one (v : Field s Q) : ‖lay s v‖ = ‖v‖ := lay_norm _ v

/-- The other waves are empty. -/
theorem lay_empty (v : Field s Q) (n : κ →₀ ℕ) (hn : lay s v n ≠ 0) (i : κ) (hi : i ∉ s) : n i = 0 := by
  by_contra no
  exact hn (lay_else v fun m e => no (by rw [← e, there_out _ hi]))

theorem lay_same {x : Field κ Q} {v : Field s Q} (h : ∀ m, x (there s m) = v m) (h' : ∀ n, (∀ m, there s m ≠ n) → x n = 0) : x = lay s v := same fun n => by
  by_cases e : ∃ m, there s m = n
  · obtain ⟨m, rfl⟩ := e
    rw [h, lay_there]
  · push_neg at e
    rw [h' n e, lay_else v e]

/-- **The chances are the same.** -/
theorem lay_chance (v : Field s Q) (A : Set (κ →₀ ℕ)) : chance A (lay s v) = chance (there s ⁻¹' A) v := by
  have z : ∀ n ∈ A \ (Set.range (there s) ∩ A), ‖lay s v n‖ ^ 2 = 0 := fun n hn => by
    rw [lay_else v fun m e => hn.2 ⟨⟨m, e⟩, hn.1⟩, norm_zero, zero_pow two_ne_zero]
  have b := setIntegral_eq_of_subset_of_forall_diff_eq_zero (μ := Measure.count) (MeasurableSet.of_discrete (s := A)) Set.inter_subset_right z
  have m : MeasurableEmbedding (there s) := ⟨there_inj s, measurable_of_countable _, fun _ _ => MeasurableSet.of_discrete⟩
  have r : (Measure.count : Measure (κ →₀ ℕ)).restrict (Set.range (there s) ∩ A) = (Measure.map (there s) Measure.count).restrict A := by
    rw [Morewaves.fewer (there_inj s), Measure.restrict_restrict MeasurableSet.of_discrete, Set.inter_comm]
  have k : ∀ F : (κ →₀ ℕ) → ℝ, ∫ n in Set.range (there s) ∩ A, F n ∂Measure.count = ∫ x in there s ⁻¹' A, F (there s x) ∂Measure.count := fun F => by
    rw [r, m.setIntegral_map]
  rw [chance, chance, b, k]
  simp only [lay_there]

theorem lay_beside (B : Q →L[ℂ] Q) (v : Field s Q) : beside B (lay s v) = lay s (beside B v) :=
  lay_same (fun m => by rw [beside_at, lay_there, beside_at]) fun n h => by rw [beside_at, lay_else v h, map_zero]

theorem lay_dim (k : s) (N : ℕ) (v : Field s Q) : dim (k : κ) N (lay s v) = lay s (dim k N v) :=
  lay_same (fun m => by rw [dim_at, lay_there, dim_at, there_at]) fun n h => by rw [dim_at, lay_else v h, smul_zero]

theorem lay_hand (k : s) (v : Field s Q) : hand (k : κ) (lay s v) = lay s (hand k v) :=
  lay_same (fun m => by rw [hand_at, hand_at, ← there_add, lay_there]) fun n h => by rw [hand_at, lay_else v (there_not h k 1)]

theorem lay_put (k : s) (v : Field s Q) : adjoint (hand (W := Q) (k : κ)) (lay s v) = lay s (adjoint (hand (W := Q) k) v) := by
  rw [hand_take, hand_take]
  refine lay_same (fun m => ?_) fun n h => ?_
  · by_cases o : Finsupp.single k 1 ≤ m
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + Finsupp.single k 1 := ⟨m - Finsupp.single k 1, (tsub_add_cancel_of_le o).symm⟩
      rw [there_add, put_at, put_at, lay_there]
    · rw [put_none _ _ o, put_none _ _ fun o' => o ?_]
      have := o' k
      rw [there_at, Finsupp.single_eq_same] at this
      exact Finsupp.single_le_iff.mpr this
  · by_cases o : Finsupp.single (k : κ) 1 ≤ n
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + Finsupp.single (k : κ) 1 := ⟨n - Finsupp.single (k : κ) 1, (tsub_add_cancel_of_le o).symm⟩
      rw [put_at, lay_else v fun m e => h (m + Finsupp.single k 1) (by rw [there_add, e])]
    · exact put_none _ _ o

/-- The interaction is a sum over the waves. -/
theorem glow_sum {κ : Type*} [Countable κ] (g : κ → Q →L[ℂ] Q) (N : κ → ℕ) (s : Finset κ) : glow g N s = ∑ k ∈ s, glow (fun _ => g k) N {k} := by
  rw [glow]
  exact Finset.sum_congr rfl fun k _ => by rw [glow, Finset.sum_singleton]

/-- The matter does the same to the waves of `s`. -/
theorem lay_glow (g : κ → Q →L[ℂ] Q) (N : κ → ℕ) (v : Field s Q) : glow g N s (lay s v) = lay s (glow (fun k : s => g k) (fun k => N k) Finset.univ v) := by
  rw [glow_sum, glow_sum, ← Finset.sum_coe_sort s, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Lawstands.glow_one, Lawstands.glow_one, lay_dim, lay_hand, lay_beside, lay_beside, lay_put, lay_dim, map_add]

theorem lay_ticks {f : κ → ℝ} {P P' : ℝ → Q ≃ₗᵢ[ℂ] Q} {e : ℝ} (hP : ∀ t q, P' t q = turn (-e * t) • P t q) (t : ℝ) (v : Field s Q) : law f P' t (lay s v) = turn (-e * t) • lay s (law (fun k : s => f k) P t v) := by
  rw [← map_smul]
  refine lay_same (fun m => ?_) fun n h => by rw [Atomlight.law_at, lay_else v h, map_zero, smul_zero]
  rw [Atomlight.law_at, lay_there, at_smul, Atomlight.law_at, hP, there_energy, smul_comm]

/-- **A state that never changes stays one if there are more waves**, and also if the matter has a further constant energy `e`. `U'` is the law of the matter with the waves of `s`, and `U` is its law with all waves. -/
theorem more_rests {f : κ → ℝ} {P P' : ℝ → Q ≃ₗᵢ[ℂ] Q} {e E : ℝ} (hP : ∀ t q, P' t q = turn (-e * t) • P t q) {g : κ → Q →L[ℂ] Q} {N : κ → ℕ} {U' : ℝ → Field s Q ≃ₗᵢ[ℂ] Field s Q} {U : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q} (hU' : Evolves (law (fun k : s => f k) P) U' fun _ => glow (fun k : s => g k) (fun k => N k) Finset.univ) (hU : Evolves (law f P') U fun _ => glow g N s) {v : Field s Q} (rest : ∀ t, U' t v = turn (-E * t) • v) (t : ℝ) : U t (lay s v) = turn (-(E + e) * t) • lay s v := by
  have c := carried hU' hU (lay s) (c := -e) (fun t x => lay_ticks hP t x) (fun _ x => lay_glow g N x) t v
  rw [c, rest, map_smul, smul_smul, ← turn_add]
  congr 2
  ring

#print axioms there_inj
#print axioms there_at
#print axioms there_out
#print axioms there_add
#print axioms there_energy
#print axioms there_of
#print axioms there_not
#print axioms lay_there
#print axioms lay_else
#print axioms lay_one
#print axioms lay_empty
#print axioms lay_same
#print axioms lay_chance
#print axioms lay_beside
#print axioms lay_dim
#print axioms lay_hand
#print axioms lay_put
#print axioms glow_sum
#print axioms lay_glow
#print axioms lay_ticks
#print axioms more_rests
end Manylaid
