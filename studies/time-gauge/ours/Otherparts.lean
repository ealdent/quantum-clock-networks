import Evenhanded
import Partless
import Dicke

/- **One universe, and several divisions of it.** The universe has `2 n` clocks with two levels each, `n` of them in the upper level, and all ways to choose these have the same amplitude. The statements about other divisions are tried on it. So none of them is empty. -/
namespace Otherparts
open scoped InnerProductSpace ComplexConjugate
open Accord Instants OneTime Mostly Dicke Retold Evenhanded Partless MeasureTheory ContinuousLinearMap

variable {N : ℕ}

/-- What the average hand makes of the state has the same amplitude for all sets of the same size. -/
theorem flat (n : ℕ) {s u : Finset (Fin N)} (h : s.card = u.card) : mean low (together N n) s = mean low (together N n) u := by
  have e : ∀ s : Finset (Fin N), (∑ i, low i (together N n)) s = ((N - s.card : ℕ) : ℂ) * (if s.card + 1 = n then (((√(N.choose n))⁻¹ : ℝ) : ℂ) else 0) := fun s => by
    have : (∑ i, low i (together N n)) s = ∑ i, low i (together N n) s := map_sum (EuclideanSpace.proj s : Pairs N →L[ℂ] ℂ) (fun i => low i (together N n)) Finset.univ
    rw [this]
    simp only [low_apply, together_apply]
    have c : ∀ i, (if i ∈ s then (0 : ℂ) else if (insert i s).card = n then (((√(N.choose n))⁻¹ : ℝ) : ℂ) else 0) = if i ∈ s then 0 else if s.card + 1 = n then (((√(N.choose n))⁻¹ : ℝ) : ℂ) else 0 := fun i => by
      by_cases a : i ∈ s
      · rw [if_pos a, if_pos a]
      · rw [if_neg a, if_neg a, Finset.card_insert_of_notMem a]
    have k : (Finset.univ.filter fun i => i ∉ s).card = N - s.card := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp
    rw [Finset.sum_congr rfl fun i _ => c i, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, k]
  rw [mean_apply, PiLp.smul_apply, PiLp.smul_apply, e, e, h]

/-- The phase of the state is the one that belongs to its energy. -/
theorem phase {n : ℕ} (h : n ≤ N) {ω t : ℝ} {p : ℂ} (hp : go ω t (together N n) = p • together N n) : p = turn (ω * t * n) := by
  have q : go ω t (together N n) = turn (ω * t * n) • together N n := by
    ext s
    rw [go, spin_apply, PiLp.smul_apply, together_apply, smul_eq_mul]
    split_ifs with c
    · rw [c]
    · simp
  have z : (p - turn (ω * t * n)) • together N n = 0 := by rw [sub_smul, ← hp, ← q, sub_self]
  refine sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right fun k => ?_)
  have := together_one h
  rw [k, norm_zero] at this
  exact zero_ne_one this

/-- **The clocks of this universe keep their own energy.** -/
theorem keep {n : ℕ} {ω : ℝ} : Keeps (Evenhanded.level (go (N := N) ω) (together N n)) low := fun i => by
  have c : ∀ t v, spin (fun s => if i ∈ s then Real.pi else 0) (go ω t v) = go ω t (spin (fun s => if i ∈ s then Real.pi else 0) v) := fun t v => by
    ext s
    simp only [go, spin_apply]
    ring
  refine ⟨spin fun s => if i ∈ s then Real.pi else 0, turn Real.pi, ?_, fun v hv t p hp => ?_, fun v => ?_, fun j hj v => ?_⟩
  · rw [turn, Complex.exp_pi_mul_I]
    norm_num
  · rw [← c, hv t p hp, map_smul]
  · ext s
    rw [PiLp.smul_apply, low_apply, spin_apply, spin_apply, low_apply, smul_eq_mul]
    by_cases c : i ∈ s <;> simp [c, turn]
  · ext s
    rw [low_apply, spin_apply, spin_apply, low_apply]
    by_cases c : j ∈ s <;> by_cases d : i ∈ s <;> simp [c, d, hj.symm]

/-- **One universe, three divisions.** The universe has `2 n` clocks, with `n` at least two, and it never changes.

* In the first division the pairs of clocks agree with more than one quarter.
* Among all divisions that a change of description with the same energy makes from the first, the share of those in which the clocks agree with one quarter or more is at most `2 / n`.
* There is another division, with the same energy and the same state, in which the clocks agree exactly as well as in the first, and the two crowds do not agree with each other at all. -/
theorem three {n : ℕ} (hn : 2 ≤ n) {ω : ℝ} (hω : ω ≠ 0) :
    1 / 4 < accord low (together (2 * n) n) ∧
      (even (go (N := 2 * n) ω)).real {g | 1 / 4 ≤ accord (moved (act (go ω) g) low) (together (2 * n) n)} ≤ 2 / n ∧
      ∃ W : Pairs (2 * n) ≃ₗᵢ[ℂ] Pairs (2 * n), Same (go ω) (together (2 * n) n) W ∧ Timeless (go ω) (moved W low) ω (together (2 * n) n) ∧
        accord (moved W low) (together (2 * n) n) = accord low (together (2 * n) n) ∧ ⟪mean low (together (2 * n) n), mean (moved W low) (together (2 * n) n)⟫_ℂ = 0 := by
  have le : n ≤ 2 * n := by omega
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have T := timeless (N := 2 * n) le hω
  have big : 1 / 4 < accord low (together (2 * n) n) := by
    rw [agree le (by omega)]
    push_cast
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  refine ⟨big, ?_, ?_⟩
  · refine ((share T.one T.rest T.small keep).2 (1 / 4) (by norm_num)).trans (le_of_eq ?_)
    rw [Fintype.card_fin]
    push_cast
    field_simp
    norm_num
  · -- two different sets with one clock less in the upper level
    obtain ⟨s, hs, u, hu, su⟩ : ∃ s ∈ Finset.powersetCard (n - 1) (Finset.univ : Finset (Fin (2 * n))), ∃ u ∈ Finset.powersetCard (n - 1) (Finset.univ : Finset (Fin (2 * n))), s ≠ u := by
      apply Finset.one_lt_card.mp
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have a : n.choose (n - 1) = n := by
        conv_lhs => rw [show n = n - 1 + 1 by omega, Nat.add_sub_cancel]
        rw [Nat.choose_succ_self_right]
        omega
      have b : n.choose (n - 1) ≤ (2 * n).choose (n - 1) := Nat.choose_le_choose _ le
      omega
    have hs' := (Finset.mem_powersetCard.mp hs).2
    have hu' := (Finset.mem_powersetCard.mp hu).2
    set y : Pairs (2 * n) := (((√2)⁻¹ : ℝ) : ℂ) • (EuclideanSpace.single s 1 - EuclideanSpace.single u 1) with hy
    have at_ : ∀ v : Finset (Fin (2 * n)), v.card ≠ n - 1 → y v = 0 := fun v hv => by
      have h1 : v ≠ s := fun e => hv (e ▸ hs')
      have h2 : v ≠ u := fun e => hv (e ▸ hu')
      simp [hy, h1, h2]
    refine another T ?_ (y := y) ?_ (fun t p hp => ?_) ?_
    · refine lt_of_le_of_lt ?_ big
      rw [Fintype.card_fin]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · have o : ‖(EuclideanSpace.single s 1 - EuclideanSpace.single u 1 : Pairs (2 * n))‖ ^ 2 = 2 := by
        rw [@norm_sub_sq ℂ]
        simp only [EuclideanSpace.norm_single, EuclideanSpace.inner_single_right, EuclideanSpace.single_apply, if_neg su.symm]
        norm_num
      have r : ‖(EuclideanSpace.single s 1 - EuclideanSpace.single u 1 : Pairs (2 * n))‖ = √2 := by rw [← o, Real.sqrt_sq (norm_nonneg _)]
      rw [hy, norm_smul, r, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by positivity)]
    · rw [phase le hp]
      ext v
      rw [go, spin_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases c : v.card = n - 1
      · congr 1
        have : conj (turn (ω * t)) = turn (-(ω * t)) := by
          rw [turn, turn, ← Complex.exp_conj]
          simp
        rw [this, mul_comm, ← turn_add, c]
        congr 1
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      · rw [at_ v c, mul_zero, mul_zero]
    · rw [hy, inner_smul_right, inner_sub_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, flat n (hs'.trans hu'.symm), sub_self, mul_zero]

/-- Any two hands commute. -/
theorem free (i j : Fin N) : low i * low j = low j * low i := by
  rcases eq_or_ne i j with e | e
  · rw [e]
  ext Ψ s
  simp only [ContinuousLinearMap.mul_apply, low_apply, Finset.mem_insert]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi, hj, e, e.symm]
  rw [Finset.insert_comm]

/-- All pairs of different clocks agree equally well. -/
theorem alike (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ i j : Fin N, i ≠ j → ⟪low i (together N n), low j (together N n)⟫_ℂ = c := by
  refine ⟨(N - 2).choose (n - 1) * (if n = 0 then 0 else ((√(N.choose n))⁻¹) ^ 2), by positivity, fun i j hij => ?_⟩
  set q : ℝ := (√(N.choose n))⁻¹ with hq
  have e : ∀ s : Finset (Fin N), ⟪low i (together N n) s, low j (together N n) s⟫_ℂ = if s ∈ Finset.powersetCard (n - 1) ((Finset.univ.erase i).erase j) then (if n = 0 then 0 else ((q ^ 2 : ℝ) : ℂ)) else 0 := fun s => by
    have m : s ∈ Finset.powersetCard (n - 1) ((Finset.univ.erase i).erase j) ↔ (i ∉ s ∧ j ∉ s) ∧ s.card = n - 1 := by
      rw [Finset.mem_powersetCard]
      refine and_congr_left fun _ => ⟨fun h => ⟨fun k => ?_, fun k => ?_⟩, fun h x hx => ?_⟩
      · have := h k; simp at this
      · have := h k; simp at this
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun k => h.2 (k ▸ hx), fun k => h.1 (k ▸ hx)⟩
    simp only [low_apply, together_apply, m]
    by_cases hi : i ∈ s
    · simp [hi]
    by_cases hj : j ∈ s
    · simp [hj]
    simp only [hi, hj, not_false_eq_true, and_self, true_and, if_false, Finset.card_insert_of_notMem]
    by_cases c : s.card + 1 = n
    · rw [if_pos c, if_pos (by omega), if_neg (by omega)]
      simp [pow_two, hq]
    · rw [if_neg c, inner_zero_left]
      split_ifs with d z
      · rfl
      · omega
      · rfl
  rw [PiLp.inner_apply, Finset.sum_congr rfl fun s _ => e s, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have k : (Finset.univ.filter fun s => s ∈ Finset.powersetCard (n - 1) ((Finset.univ.erase i).erase j)).card = (N - 2).choose (n - 1) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_powersetCard, Finset.card_erase_of_mem (by simp [hij.symm]), Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    congr 1
  rw [k]
  split_ifs <;> push_cast <;> rfl

/-- **Two groups of clocks in one universe show the same time.** With `2 n` clocks and at most `n / 4` moments, take any two groups of `m` clocks without overlap. At every moment they differ by at most `√(2 / m) / √((1 / 8) ^ K)`. -/
theorem any_two {n K : ℕ} (hK : K ≠ 0) (h : 4 * K ≤ n) {ω : ℝ} (hω : ω ≠ 0) {A B : Finset (Fin (2 * n))} (hAB : Disjoint A B) {m : ℕ} (hm : 0 < m) (hA : A.card = m) (hB : B.card = m) (θ : ℝ) :
    ‖group low A (moment low (together (2 * n) n) K θ) - group low B (moment low (together (2 * n) n) K θ)‖ ≤ √(2 / m) / √((1 / 8) ^ K) := by
  have K1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have k : (4 * K : ℝ) ≤ n := by exact_mod_cast h
  have big : 1 / 4 < accord low (together (2 * n) n) := by
    rw [agree (by omega) (by omega)]
    push_cast
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have small : (K - 1 : ℝ) / Fintype.card (Fin (2 * n)) ≤ 1 / 8 := by
    rw [Fintype.card_fin]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨c, c0, hc⟩ := alike (N := 2 * n) n
  refine (groups (timeless (by omega) hω) hK (by linarith) free c0 hc hAB hm hA hB θ).trans ?_
  gcongr
  linarith

/-- **Hands that are not separate parts can still show a time.** Every clock is counted twice, so each hand has a partner that is the same operator, and the hands are not separate. The theorem without parts still gives `K` moments if there are enough clocks. -/
theorem twice {n K : ℕ} (hK : K ≠ 0) (h : 4 * K ≤ n) {ω : ℝ} (hω : ω ≠ 0) :
    ¬ Separate (fun i : Fin (2 * n) × Fin 2 => low i.1) ∧
      Orthonormal ℂ (fun k : Fin K => moment (fun i : Fin (2 * n) × Fin 2 => low i.1) (together (2 * n) n) K (2 * Real.pi * (k : ℕ) / K)) ∧
      together (2 * n) n = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (fun i : Fin (2 * n) × Fin 2 => low i.1) (together (2 * n) n) K (2 * Real.pi * (k : ℕ) / K) := by
  have K1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
  have n0 : 0 < n := by omega
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have k : (4 * K : ℝ) ≤ n := by exact_mod_cast h
  have big : 1 / 4 < accord low (together (2 * n) n) := by
    rw [agree (by omega) (by omega)]
    push_cast
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have T := timeless (N := 2 * n) (n := n) (by omega) hω
  set a : Fin (2 * n) × Fin 2 → Pairs (2 * n) →L[ℂ] Pairs (2 * n) := fun i => low i.1 with ha
  have same : mean a = mean low := by
    rw [mean, mean, Fintype.sum_prod_type]
    simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod]
    rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
    push_cast
    field_simp
  have ac : accord a (together (2 * n) n) = accord low (together (2 * n) n) := by rw [← mean_sq, ← mean_sq, same]
  have st : stir a ≤ 1 / (2 * n) := by
    have row : ∀ i : Fin (2 * n) × Fin 2, ∑ j ∈ Finset.univ.erase i, ‖a i * adjoint (a j) - adjoint (a j) * a i‖ ≤ 2 := fun i => by
      have two : (Finset.univ.filter fun j : Fin (2 * n) × Fin 2 => j ≠ i ∧ j.1 = i.1).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        obtain ⟨x1, x2⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨y1, y2⟩ := (Finset.mem_filter.mp hy).2
        have a1 : x.2 ≠ i.2 := fun e => x1 (Prod.ext x2 e)
        have a2 : y.2 ≠ i.2 := fun e => y1 (Prod.ext y2 e)
        exact Prod.ext (x2.trans y2.symm) ((by decide : ∀ p q r : Fin 2, p ≠ r → q ≠ r → p = q) _ _ _ a1 a2)
      calc _ ≤ ∑ j ∈ Finset.univ.erase i, (if j.1 = i.1 then (2 : ℝ) else 0) := Finset.sum_le_sum fun j _ => by
            split_ifs with c
            · exact commutator_small (low_small _) (by rw [LinearIsometryEquiv.norm_map]; exact low_small _)
            · rw [show a i * adjoint (a j) = adjoint (a j) * a i from separate i.1 j.1 (Ne.symm c), sub_self, norm_zero]
        _ = (Finset.univ.filter fun j : Fin (2 * n) × Fin 2 => j ≠ i ∧ j.1 = i.1).card * 2 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 3
            ext j
            simp
        _ ≤ 1 * 2 := by gcongr; exact_mod_cast two
        _ = 2 := one_mul _
    have pos : (0 : ℝ) < (Fintype.card (Fin (2 * n) × Fin 2) : ℝ) ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      positivity
    rw [stir, div_le_div_iff₀ pos (by positivity)]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => row i
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at this
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at *
    push_cast at *
    nlinarith
  refine ⟨fun s => ?_, ?_⟩
  · have := congrArg (fun T : Pairs (2 * n) →L[ℂ] Pairs (2 * n) => T (EuclideanSpace.single ∅ 1) ∅) (s (⟨0, by omega⟩, 0) (⟨0, by omega⟩, 1) (by simp))
    simp only [ha, adjoint_low, ContinuousLinearMap.mul_apply, low_apply, high_apply] at this
    simp at this
  · have e := Partless.emerges (a := a) T.one T.rest T.runs (fun i => T.small i.1) (fun t i v => T.ticks t i.1 v) hK (by
      rw [ac]
      refine lt_of_le_of_lt ?_ big
      have c : ((Fintype.card (Fin (2 * n) × Fin 2) : ℝ))⁻¹ = 1 / (4 * n) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        push_cast
        rw [one_div]
        congr 1
        ring
      rw [c]
      have K0 : (0 : ℝ) ≤ K - 1 := by
        rw [sub_nonneg]
        exact_mod_cast K1
      calc _ ≤ (K - 1 : ℝ) * (1 / (4 * n) + 1 / (2 * n)) := by gcongr
        _ = 3 * (K - 1) / (4 * n) := by field_simp; ring
        _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith)
    exact ⟨e.1, e.2.1⟩

/-- **Without anything that keeps the hands apart, agreement is not enough.** A universe consists of one clock with two levels, and its hand is written down `N` times. These `N` hands meet every condition of the theorem except that they are different things. They agree perfectly, and still there are not even three states that can be told apart. -/
theorem crowded (hN : 0 < N) {ω : ℝ} (hω : ω ≠ 0) :
    ∃ Ψ : Pairs 1, ‖Ψ‖ = 1 ∧ (∀ t, ∃ p : ℂ, go ω t Ψ = p • Ψ) ∧ (∀ _i : Fin N, ‖low (0 : Fin 1)‖ ≤ 1) ∧ (∀ t (_i : Fin N) v, low (0 : Fin 1) (go ω t v) = turn (ω * t) • go ω t (low 0 v)) ∧
      accord (fun _ : Fin N => low (0 : Fin 1)) Ψ = 1 ∧ ¬ ∃ Φ : Fin 3 → Pairs 1, Orthonormal ℂ Φ := by
  have T := timeless (N := 1) (n := 1) le_rfl hω
  refine ⟨together 1 1, T.one, T.rest, fun _ => low_small 0, fun t _ v => T.ticks t 0 v, ?_, ?_⟩
  · have a := agree (N := 1) (n := 1) le_rfl one_pos
    have m1 : mean (fun _ : Fin N => low (0 : Fin 1)) = low 0 := by
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ this, one_smul]
    have m2 : mean (low (N := 1)) = low 0 := by simp [mean]
    rw [← mean_sq, m1, ← m2, mean_sq, a]
    norm_num
  · rintro ⟨Φ, h⟩
    have := h.linearIndependent.fintype_card_le_finrank
    rw [finrank_euclideanSpace] at this
    simp at this

#print axioms flat
#print axioms phase
#print axioms keep
#print axioms three
#print axioms free
#print axioms alike
#print axioms any_two
#print axioms twice
#print axioms crowded
end Otherparts
