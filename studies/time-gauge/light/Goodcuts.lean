import Cellrest

/- **Every state can be cut into cells at places where hardly anything is lost.** The cells of `Cells` begin for every wave at the numbers of a list `S`. Two things disturb the dials: what lies near the ends of the cells, and what lies outside of all cells. Both can be made small for every state whose mean numbers of quanta are finite, by the choice of the length `2 J` of the cells and of the places where they begin (`good_cuts`). Nothing is asked about the state: its numbers of quanta need not be nearly sharp. -/
namespace Goodcuts
open ContinuousLinearMap Cells Cellrest

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W]

/-- The cells that begin for each wave at a number of the list `S`. -/
def cells (κ : Type*) [Fintype κ] [DecidableEq κ] (S : Finset ℕ) : Finset (κ → ℕ) := Fintype.piFinset fun _ => S

theorem cells_mem {S : Finset ℕ} {c : κ → ℕ} : c ∈ cells κ S ↔ ∀ k, c k ∈ S := by simp [cells]

/-- The beginnings are at least `2 J` apart. -/
def Wide (J : ℕ) (S : Finset ℕ) : Prop := ∀ s ∈ S, ∀ s' ∈ S, s < s' → s + 2 * J ≤ s'

/-- Different cells have no pattern in common. -/
theorem same_cell {J : ℕ} {S : Finset ℕ} (wide : Wide J S) {c c' : κ → ℕ} (hc : c ∈ cells κ S) (hc' : c' ∈ cells κ S) {m : κ →₀ ℕ} (h : m ∈ box J c) (h' : m ∈ box J c') : c = c' := by
  funext k
  have a := box_mem.mp h k
  have b := box_mem.mp h' k
  rcases lt_trichotomy (c k) (c' k) with l | e | l
  · have := wide _ (cells_mem.mp hc k) _ (cells_mem.mp hc' k) l
    omega
  · exact e
  · have := wide _ (cells_mem.mp hc' k) _ (cells_mem.mp hc k) l
    omega

theorem cells_apart {J : ℕ} {S : Finset ℕ} (wide : Wide J S) {c c' : κ → ℕ} (hc : c ∈ cells κ S) (hc' : c' ∈ cells κ S) (ne : c ≠ c') : Disjoint (box J c) (box J c') :=
  Finset.disjoint_left.mpr fun _ h h' => ne (same_cell wide hc hc' h h')

/-- The numbers of quanta near the ends of the cells. -/
def Ends (J : ℕ) (S : Finset ℕ) (V : Set ℕ) : Prop := ∀ s ∈ S, (0 < s → s - 1 ∈ V ∧ s ∈ V) ∧ s + 2 * J - 1 ∈ V ∧ s + 2 * J ∈ V

open Classical in
/-- The squares of the states with a number of quanta of the wave `k` in `V`, each times this number and one more. -/
noncomputable def heavy (Φ : (κ →₀ ℕ) → W) (k : κ) (V : Set ℕ) (n : κ →₀ ℕ) : ℝ := if n k ∈ V then ((n k : ℝ) + 1) * ‖Φ n‖ ^ 2 else 0

omit [Fintype κ] [DecidableEq κ] in
theorem heavy_nonneg (Φ : (κ →₀ ℕ) → W) (k : κ) (V : Set ℕ) (n : κ →₀ ℕ) : 0 ≤ heavy Φ k V n := by
  unfold heavy
  split_ifs <;> positivity

omit [Fintype κ] [DecidableEq κ] in
theorem heavy_adds {Φ : (κ →₀ ℕ) → W} {k : κ} (adds : Summable fun n => ((n k : ℝ) + 1) * ‖Φ n‖ ^ 2) (V : Set ℕ) : Summable (heavy Φ k V) :=
  adds.of_nonneg_of_le (heavy_nonneg Φ k V) fun n => by
    unfold heavy
    split_ifs
    · exact le_rfl
    · positivity

/-- A finite sum is at most a whole sum into which its terms go, each to another place. -/
theorem goes_into {ι α : Type*} [DecidableEq α] (T : Finset ι) (P : ι → Prop) [DecidablePred P] (x : ι → ℝ) (goal : ι → α) {g : α → ℝ} (g0 : ∀ a, 0 ≤ g a) (gs : Summable g) (le : ∀ i ∈ T, P i → x i ≤ g (goal i)) (inj : ∀ i ∈ T, ∀ j ∈ T, P i → P j → goal i = goal j → i = j) : ∑ i ∈ T, (if P i then x i else 0) ≤ ∑' a, g a := by
  rw [← Finset.sum_filter]
  have i' : Set.InjOn goal (T.filter P : Set ι) := fun i hi j hj e => by
    have a := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
    have b := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
    exact inj i a.1 j b.1 a.2 b.2 e
  calc ∑ i ∈ T.filter P, x i ≤ ∑ i ∈ T.filter P, g (goal i) := Finset.sum_le_sum fun i hi => le i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ = ∑ a ∈ (T.filter P).image goal, g a := (Finset.sum_image i').symm
    _ ≤ _ := gs.sum_le_tsum _ fun a _ => g0 a

variable [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The rests of all cells together.** -/
theorem strays {J : ℕ} (J0 : J ≠ 0) {S : Finset ℕ} (wide : Wide J S) {V : Set ℕ} (ends : Ends J S V) (A : κ → W →L[ℂ] W) {Φ : (κ →₀ ℕ) → W} (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (adds : ∀ k, Summable fun n => ((n k : ℝ) + 1) * ‖Φ n‖ ^ 2) {z : κ → ℂ} (hz : ∀ k, ‖z k‖ = 1) :
    ∑ c ∈ cells κ S, ∑ m ∈ box J c, ‖∑ k, (more J c A Φ z k m + less J c A Φ z k m)‖ ^ 2 ≤ 16 * Fintype.card κ * ∑ k, ‖A k‖ ^ 2 * (J + ∑' n, heavy Φ k V n) := by
  have pairs : ∀ i ∈ (cells κ S).sigma fun c => box J c, i.1 ∈ cells κ S ∧ i.2 ∈ box J i.1 := fun i hi => Finset.mem_sigma.mp hi
  have uniq : ∀ i ∈ (cells κ S).sigma fun c => box J c, ∀ j ∈ (cells κ S).sigma fun c => box J c, i.2 = j.2 → i = j := fun i hi j hj e => by
    obtain ⟨c, m⟩ := i
    obtain ⟨c', m'⟩ := j
    simp only at e
    subst e
    have := same_cell wide (pairs _ hi).1 (pairs _ hj).1 (pairs _ hi).2 (pairs _ hj).2
    simp only at this
    subst this
    rfl
  have all : ∀ F : (κ → ℕ) → (κ →₀ ℕ) → ℝ, ∑ c ∈ cells κ S, ∑ m ∈ box J c, F c m = ∑ i ∈ (cells κ S).sigma fun c => box J c, F i.1 i.2 := fun F => (Finset.sum_sigma (cells κ S) (fun c => box J c) fun i => F i.1 i.2).symm
  have inside : ∑ i ∈ (cells κ S).sigma fun c => box J c, ‖Φ i.2‖ ^ 2 ≤ 1 := by
    have k := goes_into ((cells κ S).sigma fun c => box J c) (fun _ => True) (fun i => ‖Φ i.2‖ ^ 2) (fun i => i.2) (g := fun n => ‖Φ n‖ ^ 2) (fun _ => by positivity) one.summable (fun i _ _ => le_rfl) fun i hi j hj _ _ e => uniq i hi j hj e
    rw [one.tsum_eq] at k
    simpa using k
  have big : ∀ (k : κ) (n : κ →₀ ℕ), n k ∈ V → ∀ x : ℝ, x ≤ n k + 1 → x * ‖Φ n‖ ^ 2 ≤ heavy Φ k V n := fun k n hn x hx => by
    rw [heavy, if_pos hn]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have up : ∀ k, ∑ c ∈ cells κ S, ∑ m ∈ box J c, ‖more J c A Φ z k m‖ ^ 2 ≤ ‖A k‖ ^ 2 * (4 * J + 4 * ∑' n, heavy Φ k V n) := fun k => by
    have H := heavy_adds (adds k) V
    have H0 := heavy_nonneg Φ k V
    have s1 : ∑ c ∈ cells κ S, ∑ m ∈ box J c, (2 * J : ℝ) * ‖Φ (before J c k m)‖ ^ 2 ≤ (2 * J : ℝ) := by
      have e : ∀ c, ∑ m ∈ box J c, (2 * J : ℝ) * ‖Φ (before J c k m)‖ ^ 2 = ∑ m ∈ box J c, (2 * J : ℝ) * ‖Φ m‖ ^ 2 := fun c =>
        Finset.sum_nbij' (before J c k) (after J c k) (fun n hn => before_mem k hn) (fun m hm => after_mem k hm) (fun n hn => after_before k hn) (fun m hm => before_after k hm) fun _ _ => rfl
      rw [Finset.sum_congr rfl fun c _ => e c, all fun _ m => 2 * J * ‖Φ m‖ ^ 2, ← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) inside
    have s2 : ∑ c ∈ cells κ S, ∑ m ∈ box J c, (if m k = c k then c k * ‖Φ (m - Finsupp.single k 1)‖ ^ 2 else 0) ≤ ∑' n, heavy Φ k V n := by
      rw [all fun c m => if m k = c k then c k * ‖Φ (m - Finsupp.single k 1)‖ ^ 2 else 0]
      have e : ∀ i ∈ (cells κ S).sigma fun c => box J c, (if i.2 k = i.1 k then (i.1 k : ℝ) * ‖Φ (i.2 - Finsupp.single k 1)‖ ^ 2 else 0) = if i.2 k = i.1 k ∧ 0 < i.1 k then (i.1 k : ℝ) * ‖Φ (i.2 - Finsupp.single k 1)‖ ^ 2 else 0 := fun i _ => by
        by_cases h : i.2 k = i.1 k
        · rcases Nat.eq_zero_or_pos (i.1 k) with z0 | p
          · simp [z0]
          · rw [if_pos h, if_pos ⟨h, p⟩]
        · rw [if_neg h, if_neg fun q => h q.1]
      rw [Finset.sum_congr rfl e]
      refine goes_into _ _ _ (fun i => i.2 - Finsupp.single k 1) H0 H (fun i hi hp => ?_) fun i hi j hj hp hq e => uniq i hi j hj ?_
      · have l : (i.2 - Finsupp.single k 1 : κ →₀ ℕ) k = i.1 k - 1 := by rw [sub_at, if_pos rfl, hp.1]
        refine big k _ (by rw [l]; exact ((ends _ (cells_mem.mp (pairs i hi).1 k)).1 hp.2).1) _ ?_
        rw [l, Nat.cast_sub hp.2]
        simp
      · have a : Finsupp.single k 1 ≤ i.2 := Finsupp.single_le_iff.mpr (by omega)
        have b : Finsupp.single k 1 ≤ j.2 := Finsupp.single_le_iff.mpr (by omega)
        simp only at e
        rw [← tsub_add_cancel_of_le a, ← tsub_add_cancel_of_le b, e]
    have s3 : ∑ c ∈ cells κ S, ∑ m ∈ box J c, (if m k = c k then c k * ‖Φ (before J c k m)‖ ^ 2 else 0) ≤ ∑' n, heavy Φ k V n := by
      rw [all fun c m => if m k = c k then c k * ‖Φ (before J c k m)‖ ^ 2 else 0]
      refine goes_into _ (fun i => i.2 k = i.1 k) _ (fun i => before J i.1 k i.2) H0 H (fun i hi hp => ?_) fun i hi j hj hp hq e => uniq i hi j hj ?_
      · have l : (before J i.1 k i.2) k = i.1 k + 2 * J - 1 := by rw [before, if_pos hp, add_at, if_pos rfl, hp]; omega
        refine big k _ (by rw [l]; exact (ends _ (cells_mem.mp (pairs i hi).1 k)).2.1) _ ?_
        rw [l]
        exact_mod_cast (by omega : i.1 k ≤ i.1 k + 2 * J - 1 + 1)
      · simp only [before] at e
        rw [if_pos hp, if_pos hq] at e
        exact add_right_cancel e
    have t : ∑ c ∈ cells κ S, ∑ m ∈ box J c, ‖more J c A Φ z k m‖ ^ 2 ≤ ∑ c ∈ cells κ S, ∑ m ∈ box J c, 2 * ‖A k‖ ^ 2 * (2 * J * ‖Φ (before J c k m)‖ ^ 2 + ((if m k = c k then c k * ‖Φ (m - Finsupp.single k 1)‖ ^ 2 else 0) + if m k = c k then c k * ‖Φ (before J c k m)‖ ^ 2 else 0)) :=
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun m hm => more_small (hz k) hm
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at t s1
    have := mul_le_mul_of_nonneg_left (add_le_add s1 (add_le_add s2 s3)) (by positivity : 0 ≤ 2 * ‖A k‖ ^ 2)
    linarith
  have down : ∀ k, ∑ c ∈ cells κ S, ∑ m ∈ box J c, ‖less J c A Φ z k m‖ ^ 2 ≤ ‖A k‖ ^ 2 * (4 * J + 4 * ∑' n, heavy Φ k V n) := fun k => by
    have H := heavy_adds (adds k) V
    have H0 := heavy_nonneg Φ k V
    have s1 : ∑ c ∈ cells κ S, ∑ m ∈ box J c, (2 * J : ℝ) * ‖Φ (after J c k m)‖ ^ 2 ≤ (2 * J : ℝ) := by
      have e : ∀ c, ∑ m ∈ box J c, (2 * J : ℝ) * ‖Φ (after J c k m)‖ ^ 2 = ∑ m ∈ box J c, (2 * J : ℝ) * ‖Φ m‖ ^ 2 := fun c =>
        Finset.sum_nbij' (after J c k) (before J c k) (fun n hn => after_mem k hn) (fun m hm => before_mem k hm) (fun n hn => before_after k hn) (fun m hm => after_before k hm) fun _ _ => rfl
      rw [Finset.sum_congr rfl fun c _ => e c, all fun _ m => 2 * J * ‖Φ m‖ ^ 2, ← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) inside
    have s2 : ∑ c ∈ cells κ S, ∑ m ∈ box J c, (if m k + 1 = c k + 2 * J then ((c k : ℝ) + 2 * J) * ‖Φ (m + Finsupp.single k 1)‖ ^ 2 else 0) ≤ ∑' n, heavy Φ k V n := by
      rw [all fun c m => if m k + 1 = c k + 2 * J then ((c k : ℝ) + 2 * J) * ‖Φ (m + Finsupp.single k 1)‖ ^ 2 else 0]
      refine goes_into _ (fun i => i.2 k + 1 = i.1 k + 2 * J) _ (fun i => i.2 + Finsupp.single k 1) H0 H (fun i hi hp => ?_) fun i hi j hj hp hq e => uniq i hi j hj (add_right_cancel e)
      have l : (i.2 + Finsupp.single k 1 : κ →₀ ℕ) k = i.1 k + 2 * J := by rw [add_at, if_pos rfl, hp]
      refine big k _ (by rw [l]; exact (ends _ (cells_mem.mp (pairs i hi).1 k)).2.2) _ ?_
      rw [l]
      push_cast
      linarith
    have s3 : ∑ c ∈ cells κ S, ∑ m ∈ box J c, (if m k + 1 = c k + 2 * J then (c k : ℝ) * ‖Φ (after J c k m)‖ ^ 2 else 0) ≤ ∑' n, heavy Φ k V n := by
      rw [all fun c m => if m k + 1 = c k + 2 * J then (c k : ℝ) * ‖Φ (after J c k m)‖ ^ 2 else 0]
      have e : ∀ i ∈ (cells κ S).sigma fun c => box J c, (if i.2 k + 1 = i.1 k + 2 * J then (i.1 k : ℝ) * ‖Φ (after J i.1 k i.2)‖ ^ 2 else 0) = if i.2 k + 1 = i.1 k + 2 * J ∧ 0 < i.1 k then (i.1 k : ℝ) * ‖Φ (after J i.1 k i.2)‖ ^ 2 else 0 := fun i _ => by
        by_cases h : i.2 k + 1 = i.1 k + 2 * J
        · rcases Nat.eq_zero_or_pos (i.1 k) with z0 | p
          · simp [z0]
          · rw [if_pos h, if_pos ⟨h, p⟩]
        · rw [if_neg h, if_neg fun q => h q.1]
      rw [Finset.sum_congr rfl e]
      refine goes_into _ _ _ (fun i => after J i.1 k i.2) H0 H (fun i hi hp => ?_) fun i hi j hj hp hq e => uniq i hi j hj ?_
      · have l : (after J i.1 k i.2) k = i.1 k := by rw [after, if_pos hp.1, sub_at, if_pos rfl]; omega
        refine big k _ (by rw [l]; exact ((ends _ (cells_mem.mp (pairs i hi).1 k)).1 hp.2).2) _ ?_
        rw [l]
        linarith
      · simp only [after] at e
        rw [if_pos hp.1, if_pos hq.1] at e
        have a : Finsupp.single k (2 * J - 1) ≤ i.2 := Finsupp.single_le_iff.mpr (by omega)
        have b : Finsupp.single k (2 * J - 1) ≤ j.2 := Finsupp.single_le_iff.mpr (by omega)
        rw [← tsub_add_cancel_of_le a, ← tsub_add_cancel_of_le b, e]
    have t : ∑ c ∈ cells κ S, ∑ m ∈ box J c, ‖less J c A Φ z k m‖ ^ 2 ≤ ∑ c ∈ cells κ S, ∑ m ∈ box J c, 2 * ‖A k‖ ^ 2 * (2 * J * ‖Φ (after J c k m)‖ ^ 2 + ((if m k + 1 = c k + 2 * J then (c k + 2 * J) * ‖Φ (m + Finsupp.single k 1)‖ ^ 2 else 0) + if m k + 1 = c k + 2 * J then c k * ‖Φ (after J c k m)‖ ^ 2 else 0)) :=
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun m hm => less_small (hz k) hm
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at t s1
    have := mul_le_mul_of_nonneg_left (add_le_add s1 (add_le_add s2 s3)) (by positivity : 0 ≤ 2 * ‖A k‖ ^ 2)
    linarith
  have each : ∀ c m, ‖∑ k, (more J c A Φ z k m + less J c A Φ z k m)‖ ^ 2 ≤ 2 * Fintype.card κ * ∑ k, (‖more J c A Φ z k m‖ ^ 2 + ‖less J c A Φ z k m‖ ^ 2) := fun c m => by
    have a := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ fun k => more J c A Φ z k m + less J c A Φ z k m) 2
    have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : κ => (1 : ℝ)) fun k => ‖more J c A Φ z k m + less J c A Φ z k m‖
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at b
    have d : ∑ k, ‖more J c A Φ z k m + less J c A Φ z k m‖ ^ 2 ≤ ∑ k, 2 * (‖more J c A Φ z k m‖ ^ 2 + ‖less J c A Φ z k m‖ ^ 2) := Finset.sum_le_sum fun k _ => two_sq (norm_add_le _ _) (norm_nonneg _)
    rw [← Finset.mul_sum] at d
    have f := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ Fintype.card κ)
    rw [Finset.card_univ] at b
    linarith
  refine (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun m _ => each c m).trans ?_
  simp only [← Finset.mul_sum]
  have sw : ∑ c ∈ cells κ S, ∑ m ∈ box J c, ∑ k, (‖more J c A Φ z k m‖ ^ 2 + ‖less J c A Φ z k m‖ ^ 2) = ∑ k, (∑ c ∈ cells κ S, ∑ m ∈ box J c, ‖more J c A Φ z k m‖ ^ 2 + ∑ c ∈ cells κ S, ∑ m ∈ box J c, ‖less J c A Φ z k m‖ ^ 2) := by
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      simp only [Finset.sum_comm (s := Finset.univ)]
    · rw [Finset.sum_comm]
      simp only [Finset.sum_comm (s := Finset.univ)]
  rw [sw]
  have f := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => add_le_add (up k) (down k)) (by positivity : (0 : ℝ) ≤ 2 * Fintype.card κ)
  refine f.trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

#print axioms cells_mem
#print axioms same_cell
#print axioms cells_apart
#print axioms heavy_nonneg
#print axioms heavy_adds
#print axioms goes_into
#print axioms strays
end Goodcuts
