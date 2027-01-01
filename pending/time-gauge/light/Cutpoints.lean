import Goodcuts

/- **How to choose the cells.** The cells begin at `0` and then at `2 J + 2 g + 1`, `4 J + 2 g + 1`, and so on. Between the first cell and the others there is a gap of `2 g + 1` numbers. For every state with finite mean numbers of quanta there are a length `2 J` and a gap so that little lies near the ends of the cells and little lies outside of them (`good_cuts`). The length has a bound that does not depend on the state. The reason is that many disjoint choices are offered, and the state cannot be heavy at all of them (`some_light`). -/
namespace Cutpoints
open Cells Goodcuts

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W]

open Classical in
/-- What the pattern `n` adds to the load of the numbers `V`. A single quantum has the strength `l`. -/
noncomputable def part (l : ℝ) (Φ : (κ →₀ ℕ) → W) (V : Set ℕ) (n : κ →₀ ℕ) : ℝ := ∑ k, if n k ∈ V then (1 + l ^ 2 * ((n k : ℝ) + 1)) * ‖Φ n‖ ^ 2 else 0

/-- **The load of the numbers `V`**: how much of the state has a number of quanta in `V`, and how strong the light is there. -/
noncomputable def load (l : ℝ) (Φ : (κ →₀ ℕ) → W) (V : Set ℕ) : ℝ := ∑' n, part l Φ V n

/-- The state has the length one and finite mean numbers of quanta. -/
structure Finite_mean (Φ : (κ →₀ ℕ) → W) : Prop where
  one : HasSum (fun n => ‖Φ n‖ ^ 2) 1
  adds : ∀ k, Summable fun n => ((n k : ℝ) + 1) * ‖Φ n‖ ^ 2

theorem part_nonneg (l : ℝ) (Φ : (κ →₀ ℕ) → W) (V : Set ℕ) (n : κ →₀ ℕ) : 0 ≤ part l Φ V n :=
  Finset.sum_nonneg fun k _ => by split_ifs <;> positivity

theorem part_mono (l : ℝ) (Φ : (κ →₀ ℕ) → W) {V V' : Set ℕ} (sub : V ⊆ V') (n : κ →₀ ℕ) : part l Φ V n ≤ part l Φ V' n :=
  Finset.sum_le_sum fun k _ => by
    by_cases h : n k ∈ V
    · rw [if_pos h, if_pos (sub h)]
    · rw [if_neg h]
      split_ifs <;> positivity

theorem part_adds (l : ℝ) {Φ : (κ →₀ ℕ) → W} (fin : Finite_mean Φ) (V : Set ℕ) : Summable (part l Φ V) := by
  have whole : Summable (part l Φ Set.univ) := by
    unfold part
    refine summable_sum fun k _ => ?_
    refine (fin.one.summable.add ((fin.adds k).mul_left (l ^ 2))).congr fun n => ?_
    rw [if_pos (Set.mem_univ _)]
    ring
  exact whole.of_nonneg_of_le (part_nonneg l Φ V) (part_mono l Φ (Set.subset_univ V))

theorem load_mono (l : ℝ) {Φ : (κ →₀ ℕ) → W} (fin : Finite_mean Φ) {V V' : Set ℕ} (sub : V ⊆ V') : load l Φ V ≤ load l Φ V' :=
  (part_adds l fin V).tsum_le_tsum (part_mono l Φ sub) (part_adds l fin V')

theorem load_union (l : ℝ) {Φ : (κ →₀ ℕ) → W} (fin : Finite_mean Φ) (V V' : Set ℕ) : load l Φ (V ∪ V') ≤ load l Φ V + load l Φ V' := by
  rw [load, load, load, ← (part_adds l fin V).tsum_add (part_adds l fin V')]
  refine (part_adds l fin _).tsum_le_tsum (fun n => ?_) ((part_adds l fin V).add (part_adds l fin V'))
  rw [part, part, part, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have p : 0 ≤ (1 + l ^ 2 * ((n k : ℝ) + 1)) * ‖Φ n‖ ^ 2 := by positivity
  by_cases h : n k ∈ V <;> by_cases h' : n k ∈ V' <;> simp [h, h']
  linarith

/-- The load of all numbers has a bound by the mean numbers of quanta. -/
theorem load_all (l : ℝ) {Φ : (κ →₀ ℕ) → W} (fin : Finite_mean Φ) {N : ℝ} (few : ∀ k, l ^ 2 * ∑' n : κ →₀ ℕ, ((n k : ℝ) + 1) * ‖Φ n‖ ^ 2 ≤ N) : load l Φ Set.univ ≤ Fintype.card κ * (1 + N) := by
  have e : ∀ k, HasSum (fun n : κ →₀ ℕ => (1 + l ^ 2 * ((n k : ℝ) + 1)) * ‖Φ n‖ ^ 2) (1 + l ^ 2 * ∑' n : κ →₀ ℕ, ((n k : ℝ) + 1) * ‖Φ n‖ ^ 2) := fun k =>
    (fin.one.add ((fin.adds k).hasSum.mul_left (l ^ 2))).congr_fun fun n => by ring
  have s := hasSum_sum fun k (_ : k ∈ Finset.univ) => e k
  have t : load l Φ Set.univ = ∑ k, (1 + l ^ 2 * ∑' n : κ →₀ ℕ, ((n k : ℝ) + 1) * ‖Φ n‖ ^ 2) := by
    rw [← s.tsum_eq, load]
    refine tsum_congr fun n => ?_
    simp [part]
  rw [t]
  refine (Finset.sum_le_sum fun k _ => add_le_add_left (few k) 1).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- **A state cannot be heavy everywhere**: of `M` disjoint sets of numbers at least one has at most the share `1 / M` of the whole load. -/
theorem some_light (l : ℝ) {Φ : (κ →₀ ℕ) → W} (fin : Finite_mean Φ) {M : ℕ} (M0 : 0 < M) (V : ℕ → Set ℕ) (apart : ∀ i j v, v ∈ V i → v ∈ V j → i = j) : ∃ i < M, load l Φ (V i) ≤ load l Φ Set.univ / M := by
  have m : (0 : ℝ) < M := by exact_mod_cast M0
  have all : ∑ i ∈ Finset.range M, load l Φ (V i) ≤ load l Φ Set.univ := by
    unfold load
    rw [← Summable.tsum_finsetSum fun i _ => part_adds l fin (V i)]
    refine (summable_sum fun i _ => part_adds l fin (V i)).tsum_le_tsum (fun n => ?_) (part_adds l fin _)
    unfold part
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [if_pos (Set.mem_univ _)]
    have p : 0 ≤ (1 + l ^ 2 * ((n k : ℝ) + 1)) * ‖Φ n‖ ^ 2 := by positivity
    by_cases h : ∃ i ∈ Finset.range M, n k ∈ V i
    · obtain ⟨i, hi, h⟩ := h
      rw [Finset.sum_eq_single_of_mem i hi fun j _ ne => if_neg fun h' => ne (apart j i _ h' h), if_pos h]
    · push_neg at h
      rw [Finset.sum_eq_zero fun i hi => if_neg (h i hi)]
      exact p
  obtain ⟨i, hi, le⟩ := Finset.exists_le_of_sum_le (s := Finset.range M) (f := fun i => load l Φ (V i)) (g := fun _ => load l Φ Set.univ / M) ⟨0, Finset.mem_range.mpr M0⟩ (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ m.ne']
    exact all)
  exact ⟨i, Finset.mem_range.mp hi, le⟩

/-- Where the cells begin. -/
def starts (J g I : ℕ) : Finset ℕ := insert 0 ((Finset.range I).image fun i => 2 * J + (2 * g + 1) + 2 * J * i)

theorem starts_mem {J g I s : ℕ} : s ∈ starts J g I ↔ s = 0 ∨ ∃ i < I, 2 * J + (2 * g + 1) + 2 * J * i = s := by simp [starts]

theorem starts_wide (J g I : ℕ) : Wide J (starts J g I) := by
  intro s hs s' hs' lt
  rcases starts_mem.mp hs with rfl | ⟨i, -, rfl⟩
  · rcases starts_mem.mp hs' with rfl | ⟨i', -, rfl⟩
    · omega
    · omega
  · rcases starts_mem.mp hs' with rfl | ⟨i', -, rfl⟩
    · omega
    · have a : 2 * J * i < 2 * J * i' := by omega
      have b : i + 1 ≤ i' := lt_of_mul_lt_mul_left a (Nat.zero_le _)
      have c := Nat.mul_le_mul_left (2 * J) b
      rw [mul_add, mul_one] at c
      omega

/-- Every number that is not in the gap and not too large lies in a cell. -/
theorem covered {J g I v : ℕ} (J0 : 0 < J) (small : v < I) (gap : ¬ (2 * J ≤ v ∧ v < 2 * J + (2 * g + 1))) : ∃ s ∈ starts J g I, s ≤ v ∧ v < s + 2 * J := by
  by_cases h : v < 2 * J
  · exact ⟨0, starts_mem.mpr (Or.inl rfl), by omega, by omega⟩
  · obtain ⟨u, rfl⟩ : ∃ u, v = 2 * J + (2 * g + 1) + u := ⟨v - (2 * J + (2 * g + 1)), by omega⟩
    have d := Nat.div_add_mod u (2 * J)
    have r := Nat.mod_lt u (by omega : 0 < 2 * J)
    have q := Nat.div_le_self u (2 * J)
    exact ⟨_, starts_mem.mpr (Or.inr ⟨u / (2 * J), by omega, rfl⟩), by omega, by omega⟩

/-- The numbers near the end of the first cell, and those near the ends of the other cells. -/
def edge (J g : ℕ) : Set ℕ := {v | v + 1 = 2 * J ∨ v = 2 * J} ∪ {v | v / 2 % J = g}

theorem edge_ends {J g I : ℕ} (gJ : g < J) : Ends J (starts J g I) (edge J g) := by
  have key : ∀ i, (J + g + J * i) % J = g := fun i => by
    rw [Nat.add_mul_mod_self_left, Nat.add_mod_left, Nat.mod_eq_of_lt gJ]
  have even : ∀ i, 2 * (J + g + J * i) ∈ edge J g := fun i => Or.inr (by
    show 2 * (J + g + J * i) / 2 % J = g
    rw [Nat.mul_div_cancel_left _ two_pos, key])
  have odd : ∀ i, 2 * (J + g + J * i) + 1 ∈ edge J g := fun i => Or.inr (by
    show (2 * (J + g + J * i) + 1) / 2 % J = g
    rw [show (2 * (J + g + J * i) + 1) / 2 = J + g + J * i by omega, key])
  intro s hs
  rcases starts_mem.mp hs with rfl | ⟨i, -, rfl⟩
  · refine ⟨fun h => absurd h (lt_irrefl _), Or.inl (Or.inl ?_), Or.inl (Or.inr ?_)⟩ <;> omega
  · have a : 2 * J * i = 2 * (J * i) := by ring
    have b : J * (i + 1) = J * i + J := by ring
    refine ⟨fun _ => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [show 2 * J + (2 * g + 1) + 2 * J * i - 1 = 2 * (J + g + J * i) by omega]
      exact even i
    · rw [show 2 * J + (2 * g + 1) + 2 * J * i = 2 * (J + g + J * i) + 1 by omega]
      exact odd i
    · rw [show 2 * J + (2 * g + 1) + 2 * J * i + 2 * J - 1 = 2 * (J + g + J * (i + 1)) by omega]
      exact even (i + 1)
    · rw [show 2 * J + (2 * g + 1) + 2 * J * i + 2 * J = 2 * (J + g + J * (i + 1)) + 1 by omega]
      exact odd (i + 1)

/-- **Good cells for every state.** `T` bounds the load. `G` and `M` say how many choices there are. The number `J` is a multiple of `q`, and it lies between `G` and `q (G + 1) M`. -/
theorem good_cuts [DecidableEq κ] (l : ℝ) {Φ : (κ →₀ ℕ) → W} (fin : Finite_mean Φ) {T : ℝ} (hT : load l Φ Set.univ ≤ T) {q G M : ℕ} (q0 : 0 < q) (G0 : 0 < G) (M0 : 0 < M) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ i < M, ∃ g < G, ∃ I, load l Φ (edge (q * ((G + 1) * (i + 1))) g) ≤ T / M + T / G ∧
      1 - (T / M + ε) ≤ ∑ c ∈ cells κ (starts (q * ((G + 1) * (i + 1))) g I), ∑ n ∈ box (q * ((G + 1) * (i + 1))) c, ‖Φ n‖ ^ 2 := by
  classical
  have m : (0 : ℝ) < M := by exact_mod_cast M0
  have g' : (0 : ℝ) < G := by exact_mod_cast G0
  have H0 : 0 < 2 * (q * (G + 1)) := by positivity
  obtain ⟨i, hi, li⟩ := some_light l fin M0 (fun i => {v | (v + 1) / (2 * (q * (G + 1))) = i + 1}) fun i j v (hi : _ = _) (hj : _ = _) => by omega
  set J := q * ((G + 1) * (i + 1)) with hJ
  have JH : 2 * J = 2 * (q * (G + 1)) * (i + 1) := by rw [hJ]; ring
  have HG : G + 1 ≤ q * (G + 1) := Nat.le_mul_of_pos_left _ q0
  have HJ : q * (G + 1) ≤ J := by rw [hJ, ← mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos i)
  have J0 : 0 < J := by omega
  have win : ∀ v, 2 * J ≤ v + 1 → v + 1 < 2 * J + 2 * (q * (G + 1)) → v ∈ {v | (v + 1) / (2 * (q * (G + 1))) = i + 1} := fun v h1 h2 => by
    show (v + 1) / (2 * (q * (G + 1))) = i + 1
    rw [Nat.div_eq_iff H0]
    have a : (i + 1) * (2 * (q * (G + 1))) = 2 * J := by rw [JH]; ring
    constructor
    · rw [a]; exact h1
    · rw [a]; omega
  obtain ⟨g, hg, lg⟩ := some_light l fin G0 (fun g => {v | v / 2 % J = g}) fun i j v (hi : _ = _) (hj : _ = _) => hi.symm.trans hj
  have li' : load l Φ {v | (v + 1) / (2 * (q * (G + 1))) = i + 1} ≤ T / M := li.trans (div_le_div_of_nonneg_right hT m.le)
  have lg' : load l Φ {v | v / 2 % J = g} ≤ T / G := lg.trans (div_le_div_of_nonneg_right hT g'.le)
  obtain ⟨F, hF⟩ := ((tendsto_order.mp fin.one).1 (1 - ε) (by linarith)).exists
  set I := ∑ n ∈ F, ∑ k, n k + 1 with hI
  have big : ∀ n ∈ F, ∀ k, n k < I := fun n hn k => by
    have a := Finset.single_le_sum (f := fun k => n k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have b := Finset.single_le_sum (f := fun n : κ →₀ ℕ => ∑ k, n k) (fun _ _ => Nat.zero_le _) hn
    simp only at a b
    omega
  refine ⟨i, hi, g, hg, I, ?_, ?_⟩
  · refine (load_union l fin _ _).trans (add_le_add ((load_mono l fin fun v hv => ?_).trans li') lg')
    rcases hv with (hv : v + 1 = 2 * J) | (hv : v = 2 * J)
    · exact win v (by omega) (by omega)
    · exact win v (by omega) (by omega)
  · set U := (cells κ (starts J g I)).biUnion fun c => box J c with hU
    have un : ∑ c ∈ cells κ (starts J g I), ∑ n ∈ box J c, ‖Φ n‖ ^ 2 = ∑ n ∈ U, ‖Φ n‖ ^ 2 := (Finset.sum_biUnion fun c hc c' hc' ne => cells_apart (starts_wide J g I) hc hc' ne).symm
    rw [un]
    have out : ∀ n ∈ F \ U, ‖Φ n‖ ^ 2 ≤ part l Φ {v | (v + 1) / (2 * (q * (G + 1))) = i + 1} n := fun n hn => by
      obtain ⟨hn, hu⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨k, hk⟩ : ∃ k, 2 * J ≤ n k ∧ n k < 2 * J + (2 * g + 1) := by
        by_contra all
        push_neg at all
        have cov : ∀ k, ∃ s ∈ starts J g I, s ≤ n k ∧ n k < s + 2 * J := fun k => covered J0 (big n hn k) fun h => absurd (all k h.1) (by omega)
        choose c hc hc' using cov
        exact hu (Finset.mem_biUnion.mpr ⟨c, cells_mem.mpr hc, box_mem.mpr hc'⟩)
      have a := Finset.single_le_sum (f := fun k => if n k ∈ {v | (v + 1) / (2 * (q * (G + 1))) = i + 1} then (1 + l ^ 2 * ((n k : ℝ) + 1)) * ‖Φ n‖ ^ 2 else 0) (fun k _ => by beta_reduce; split_ifs <;> positivity) (Finset.mem_univ k)
      simp only at a
      rw [if_pos (win (n k) (by omega) (by omega))] at a
      refine le_trans ?_ (a.trans (le_of_eq ?_))
      · have : 0 ≤ l ^ 2 * ((n k : ℝ) + 1) * ‖Φ n‖ ^ 2 := by positivity
        linarith
      · unfold part
        exact Finset.sum_congr rfl fun k _ => by congr
    have rest : ∑ n ∈ F \ U, ‖Φ n‖ ^ 2 ≤ T / M := (Finset.sum_le_sum out).trans (((part_adds l fin _).sum_le_tsum _ fun n _ => part_nonneg l Φ _ n).trans li')
    have tot : ∑ n ∈ F, ‖Φ n‖ ^ 2 ≤ ∑ n ∈ U, ‖Φ n‖ ^ 2 + ∑ n ∈ F \ U, ‖Φ n‖ ^ 2 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by intro n hn; simp [hn]) fun _ _ _ => sq_nonneg _
    linarith

/-- The load contains what `Goodcuts.strays` needs. -/
theorem load_heavy (l : ℝ) {Φ : (κ →₀ ℕ) → W} (fin : Finite_mean Φ) (k : κ) (V : Set ℕ) : l ^ 2 * ∑' n, heavy Φ k V n ≤ load l Φ V := by
  classical
  rw [← tsum_mul_left]
  refine ((heavy_adds (fin.adds k) V).mul_left _).tsum_le_tsum (fun n => ?_) (part_adds l fin V)
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => by split_ifs <;> positivity) (Finset.mem_univ k))
  rw [heavy]
  by_cases h : n k ∈ V
  · rw [if_pos h, if_pos h]
    nlinarith [sq_nonneg ‖Φ n‖]
  · rw [if_neg h, if_neg h, mul_zero]

#print axioms part_nonneg
#print axioms part_mono
#print axioms part_adds
#print axioms load_mono
#print axioms load_union
#print axioms load_all
#print axioms some_light
#print axioms starts_mem
#print axioms starts_wide
#print axioms covered
#print axioms edge_ends
#print axioms good_cuts
#print axioms load_heavy
end Cutpoints
