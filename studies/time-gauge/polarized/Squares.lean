import Mirror
import Outgrow

/- No state has a negative length. The flow raises every word with a letter across at a rate with a positive real part, and by the balance it does not lower the length, if states with one letter across fewer have no negative length. So one letter across after the other is added. -/
namespace Squares
open Swaps Ledger Mirror
open scoped ComplexConjugate

variable {P : Type*} {v : P → ℂ} {c : P → P}

/-- The rate of a word. -/
noncomputable def rate (v : P → ℂ) : Word P → ℂ
  | [] => 0
  | (z, d) :: r => rate v r + if d then v z + 1 / 2 else 0

/-- The rank of a word: letters across count more the farther out they stand. -/
def rank : Word P → ℕ
  | [] => 0
  | (_, d) :: r => rank r + across r + if d then 1 else 0

/-- States made of certain words. -/
noncomputable def made (A : Set (Word P)) : Submodule ℂ (States P) := Finsupp.supported ℂ ℂ A

theorem made_word {A : Set (Word P)} {w : Word P} (h : w ∈ A) : word w ∈ made A := Finsupp.single_mem_supported ℂ _ h

theorem made_put {A B : Set (Word P)} {l : P × Bool} (h : ∀ w ∈ A, l :: w ∈ B) {s : States P} (hs : s ∈ made A) : put l s ∈ made B := by
  classical
  intro w hw
  have := Finsupp.mapDomain_support (Finset.mem_coe.mp hw)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp this
  exact h u (hs hu)

theorem made_mono {A B : Set (Word P)} (h : A ⊆ B) : made A ≤ made B := Finsupp.supported_mono h

/-- Turning a letter gives words of lower rank, at the same points, with one letter across fewer. -/
theorem turned_made (w : Word P) : turned w ∈ made {w' | w'.map Prod.fst = w.map Prod.fst ∧ across w' + 1 = across w ∧ rank w' < rank w} := by
  induction w with
  | nil => exact Submodule.zero_mem _
  | cons l r ih =>
    obtain ⟨z, d⟩ := l
    refine Submodule.add_mem _ (made_put (fun w' h => ?_) ih) ?_
    · obtain ⟨p, q, k⟩ := h
      refine ⟨by simp [p], ?_, ?_⟩ <;> simp only [across, rank] <;> omega
    · cases d
      · exact Submodule.zero_mem _
      · exact made_word ⟨rfl, by simp [across], by simp [rank]⟩

/-- The flow takes a word to itself, at its rate, and to words of lower rank. -/
theorem flowed_made (w : Word P) : flowed v w - rate v w • word w ∈ made {w' | w'.map Prod.fst = w.map Prod.fst ∧ across w' = across w ∧ rank w' < rank w} := by
  induction w with
  | nil => simp [flowed, rate]
  | cons l r ih =>
    obtain ⟨z, d⟩ := l
    have first : put (z, d) (flowed v r - rate v r • word r) ∈ made {w' | w'.map Prod.fst = ((z, d) :: r).map Prod.fst ∧ across w' = across ((z, d) :: r) ∧ rank w' < rank ((z, d) :: r)} := made_put (fun w' h => by
      obtain ⟨p, q, k⟩ := h
      refine ⟨by simp [p], ?_, ?_⟩ <;> simp only [across, rank] <;> omega) ih
    cases d
    · have second : put (z, true) (turned r) ∈ made {w' | w'.map Prod.fst = ((z, false) :: r).map Prod.fst ∧ across w' = across ((z, false) :: r) ∧ rank w' < rank ((z, false) :: r)} := made_put (fun w' h => by
        obtain ⟨p, q, k⟩ := h
        refine ⟨by simp [p], ?_, ?_⟩ <;> simp only [across, rank] <;> simp <;> omega) (turned_made r)
      have := Submodule.add_mem _ first second
      convert this using 1
      simp only [flowed, rate, map_sub, map_smul, put_word, Bool.false_eq_true, if_false, add_zero]
      abel
    · convert first using 1
      simp only [flowed, rate, map_sub, map_smul, put_word, if_true, add_smul]
      abel

/-- The rates are positive once there is a letter across. -/
theorem rate_pos (hv : ∀ z, -(1 / 2) < (v z).re) (w : Word P) : 0 ≤ (rate v w).re ∧ (0 < across w → 0 < (rate v w).re) := by
  induction w with
  | nil => simp [rate, across]
  | cons l r ih =>
    obtain ⟨z, d⟩ := l
    cases d
    · simpa [rate, across] using ih
    · have : (rate v ((z, true) :: r)).re = (rate v r).re + ((v z).re + 1 / 2) := by simp [rate]
      rw [this]
      have := hv z
      exact ⟨by linarith [ih.1], fun _ => by linarith [ih.1]⟩

/-- There are finitely many words at given points. -/
theorem finitely (l : List P) : {w : Word P | w.map Prod.fst = l}.Finite := by
  induction l with
  | nil => exact (Set.finite_singleton []).subset fun w h => List.map_eq_nil_iff.mp h
  | cons z l ih =>
    refine ((ih.image (List.cons (z, false))).union (ih.image (List.cons (z, true)))).subset fun w h => ?_
    match w, h with
    | (z', d) :: r, h =>
      have h' := List.cons.inj h
      obtain rfl : z' = z := h'.1
      cases d
      · exact Or.inl ⟨r, h'.2, rfl⟩
      · exact Or.inr ⟨r, h'.2, rfl⟩

/-- The length of a state, squared. -/
noncomputable def length (v : P → ℂ) (c : P → P) (x : States P) : ℂ := pair v (bar c x) x

theorem clear_along {w : Word P} (h : across w = 0) : clear (word w) = 1 := by
  simp only [clear, spread_word]
  induction w with
  | nil => rfl
  | cons l r ih =>
    obtain ⟨z, d⟩ := l
    cases d
    · exact ih (by simpa [across] using h)
    · simp [across] at h

/-- Between states that are along everywhere the overlap does not depend on the points. -/
theorem all_along {u : Word P} (h : across u = 0) (t : States P) : pair v (word u) t = clear t := by
  induction u generalizing t with
  | nil => exact pair_bare v t
  | cons l u ih =>
    obtain ⟨y, b⟩ := l
    cases b
    · rw [← put_word, pair_put, ih (by simpa [across] using h)]
      refine LinearMap.congr_fun (f := clear ∘ₗ take v false (v y)) (g := clear) (agree fun w => ?_) t
      induction w with
      | nil =>
        change clear (take v false (v y) bare) = clear bare
        simp
      | cons l r ih' =>
        obtain ⟨z, d⟩ := l
        rw [LinearMap.comp_apply] at ih' ⊢
        rw [← put_word, take_put]
        cases d
        · simp [clear_put, ih', -put_word]
        · simp [clear_put, -put_word]
    · simp [across] at h

theorem level (hv : ∀ z, -(1 / 2) < (v z).re) (hc : ∀ z, v (c z) = conj (v z)) (cc : ∀ z, c (c z) = z) (n : ℕ) : ∀ x ∈ made {w : Word P | across w = n}, 0 ≤ (length v c x).re := by
  classical
  induction n with
  | zero =>
    intro x hx
    have a : ∀ t, pair v (bar c x) t = conj (clear x) * clear t := fun t => by
      have : pair v (bar c x) t = x.sum fun w a => conj a * clear t := by
        rw [bar, Finsupp.sum, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [map_smul, LinearMap.smul_apply, all_along, smul_eq_mul]
        have : across w = 0 := hx hw
        have k : ∀ w : Word P, across (mirror c w) = across w := fun w => by
          induction w with
          | nil => rfl
          | cons l r ih => simpa [mirror, across] using ih
        rw [k, this]
      rw [this, Finsupp.sum, ← Finset.sum_mul, ← map_sum]
      congr 2
      have : clear x = x.sum fun w a => a * clear (word w) := by
        conv_lhs => rw [← Finsupp.sum_single x]
        rw [Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [show Finsupp.single w (x w) = x w • word w by simp [word], map_smul, smul_eq_mul]
      rw [this]
      exact Finset.sum_congr rfl fun w hw => by simp only [clear_along (hx hw), mul_one]
    rw [length, a, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  | succ n ih =>
    intro x hx
    set T : Set (Word P) := (⋃ u ∈ x.support, {w : Word P | w.map Prod.fst = u.map Prod.fst}) ∩ {w | across w = n + 1}
    have fin : T.Finite := (Set.Finite.biUnion x.support.finite_toSet fun u _ => finitely _).subset Set.inter_subset_left
    haveI := fin.fintype
    have closed : ∀ w ∈ T, ∀ w' : Word P, w'.map Prod.fst = w.map Prod.fst → across w' = across w → w' ∈ T := fun w hw w' p q => by
      obtain ⟨hw, hn⟩ := hw
      simp only [Set.mem_iUnion] at hw
      obtain ⟨u, hu, e⟩ := hw
      exact ⟨Set.mem_iUnion₂.mpr ⟨u, hu, p.trans e⟩, q.trans hn⟩
    have xT : x ∈ made T := fun w hw => ⟨Set.mem_iUnion₂.mpr ⟨w, hw, rfl⟩, hx hw⟩
    have whole : ∀ s ∈ made T, s = ∑ i : T, s i • word (i : Word P) := fun s hs => by
      ext w
      rw [Finsupp.finset_sum_apply]
      by_cases m : w ∈ T
      · rw [Finset.sum_eq_single ⟨w, m⟩]
        · simp [word]
        · intro j _ hj
          have : (j : Word P) ≠ w := fun e => hj (Subtype.ext e)
          simp [word, this]
        · simp
      · have : s w = 0 := Finsupp.notMem_support_iff.mp fun h => m (hs h)
        rw [this]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        have : (j : Word P) ≠ w := fun e => m (e ▸ j.2)
        simp [word, this]
    let K : T → T → ℂ := fun i j => pair v (bar c (word (i : Word P))) (word (j : Word P))
    let build : (T → ℂ) → States P := fun a => ∑ i, a i • word (i : Word P)
    have value : ∀ a b, Outgrow.form K a b = pair v (bar c (build a)) (build b) := fun a b => by
      simp only [Outgrow.form, K, build, bar_sum, bar_smul, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have herm : ∀ s t, conj (pair v (bar c s) t) = pair v (bar c t) s := fun s t => by
      rw [← pair_bar hc, bar_bar cc, pair_comm]
    let h : T → T → ℂ := fun i j => (flowed v (j : Word P) - rate v (j : Word P) • word (j : Word P)) (i : Word P)
    have run : ∀ a, build (Outgrow.flow (fun i => rate v (i : Word P)) h a) = drift v (build a) := fun a => by
      simp only [build, Outgrow.flow, map_sum, map_smul, add_smul, Finset.sum_add_distrib, Finset.sum_smul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have m : flowed v (j : Word P) - rate v (j : Word P) • word (j : Word P) ∈ made T := made_mono (fun w' q => closed _ j.2 w' q.1 q.2.1) (flowed_made (j : Word P))
      have e := whole _ m
      have : drift v (word (j : Word P)) = rate v (j : Word P) • word (j : Word P) + ∑ i : T, h i j • word (i : Word P) := by
        rw [← e]
        simp [drift]
      rw [this, smul_add, Finset.smul_sum, smul_smul, mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
    have main := Outgrow.nowhere (K := K) (fun i j => herm _ _) (e := fun i => rate v (i : Word P)) (fun i => (rate_pos hv _).2 (by have : across (i : Word P) = n + 1 := i.2.2; omega)) (h := h) (fun i => rank (i : Word P))
      (fun i j ne => (flowed_made (j : Word P) (Finsupp.mem_support_iff.mpr ne)).2.2) (fun a => ?_) fun i => x i
    · rw [value] at main
      have : build (fun i => x i) = x := (whole x xT).symm
      rwa [this] at main
    · rw [value, run]
      set y := build a
      have yT : y ∈ made {w : Word P | across w = n + 1} := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (made_word i.2.2)
      have low : turn y ∈ made {w : Word P | across w = n} := by
        have : turn y = y.sum fun w a => a • turned w := rfl
        rw [this]
        refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ (made_mono (fun w' q => ?_) (turned_made w))
        have : across w = n + 1 := yT hw
        have := q.2.1
        simp only [Set.mem_setOf_eq]
        omega
      have b := balance v (fun y z => fun e => by
        have := congrArg Complex.re e
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
        linarith [hv y, hv z]) (bar c y) y
      rw [← bar_drift hc, ← bar_turn, ← herm, add_comm] at b
      have r := congrArg Complex.re b
      rw [Complex.add_re, Complex.conj_re] at r
      have := ih _ low
      rw [length] at this
      linarith

theorem made_sum {A : Set (Word P)} {x : States P} (hx : x ∈ made A) {M : Type*} [AddCommMonoid M] [Module ℂ M] {f : States P →ₗ[ℂ] M} (h : ∀ w ∈ A, f (word w) = 0) : f x = 0 := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [show Finsupp.single w (x w) = x w • word w by simp [word], map_smul, h w (hx hw), smul_zero]

theorem mirror_across (w : Word P) : across (mirror c w) = across w := by
  induction w with
  | nil => rfl
  | cons l r ih => simpa [mirror, across] using ih

/-- States with different numbers of letters across have no overlap. -/
theorem crosses {A B : Set (Word P)} (h : ∀ u ∈ A, ∀ w ∈ B, across u ≠ across w) {x y : States P} (hx : x ∈ made A) (hy : y ∈ made B) : pair v (bar c x) y = 0 := by
  have : bar c x ∈ made {u : Word P | ∀ w ∈ B, across u ≠ across w} := by
    rw [bar]
    exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (made_word fun w hw => by rw [mirror_across]; exact h u (hx hu) w hw)
  rw [← LinearMap.flip_apply]
  exact made_sum this fun u hu => made_sum (f := pair v (word u)) hy fun w hw => apart v u w (hu w hw)

/-- **No state has a negative length.** The points must lie to the right of `-1/2`. -/
theorem nonneg (hv : ∀ z, -(1 / 2) < (v z).re) (hc : ∀ z, v (c z) = conj (v z)) (cc : ∀ z, c (c z) = z) (x : States P) : 0 ≤ (length v c x).re := by
  classical
  suffices ∀ N : ℕ, ∀ x ∈ made {w : Word P | across w < N}, 0 ≤ (length v c x).re from
    this (x.support.sup across + 1) x fun w hw => Nat.lt_succ_of_le (Finset.le_sup hw)
  intro N
  induction N with
  | zero =>
    intro x hx
    have : x = 0 := Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun w hw => absurd (hx hw) (Nat.not_lt_zero _))
    simp [this, length]
  | succ N ih =>
    intro x hx
    have a : x.filter (fun w => across w < N) ∈ made {w : Word P | across w < N} := fun w hw => (Finset.mem_filter.mp (by simpa only [Finsupp.support_filter, Finset.mem_coe] using hw)).2
    have b : x.filter (fun w => ¬ across w < N) ∈ made {w : Word P | across w = N} := fun w hw => by
      have := Finset.mem_filter.mp (by simpa only [Finsupp.support_filter, Finset.mem_coe] using hw)
      have k : across w < N + 1 := hx this.1
      have := this.2
      simp only [Set.mem_setOf_eq]
      omega
    have e := Finsupp.filter_pos_add_filter_neg x fun w => across w < N
    rw [← e, length, bar_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, crosses (fun u hu w hw => ?_) a b, crosses (fun u hu w hw => ?_) b a, zero_add, add_zero, Complex.add_re]
    · exact add_nonneg (ih _ a) (level hv hc cc N _ b)
    · simp only [Set.mem_setOf_eq] at hu hw
      omega
    · simp only [Set.mem_setOf_eq] at hu hw
      omega

#print axioms made_word
#print axioms made_put
#print axioms made_mono
#print axioms turned_made
#print axioms flowed_made
#print axioms rate_pos
#print axioms finitely
#print axioms clear_along
#print axioms all_along
#print axioms level
#print axioms made_sum
#print axioms mirror_across
#print axioms crosses
#print axioms nonneg
end Squares
