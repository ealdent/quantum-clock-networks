import Frequent

/- **Light between two mirrors is full of clocks.** The frequencies of the waves are whole multiples of the lowest one, up to a highest frequency. Then the states with one energy can be counted. If the energy is large, nearly every state that never changes contains the clocks of `Waveclocks`. -/
namespace Overtones
open scoped InnerProductSpace ComplexConjugate
open OneTime Histories Matched Stored Waveclocks Frequent Finset

section patterns
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {m : κ → ℕ} {b : κ}

/-- The patterns of quanta with `N` units of energy. A quantum of the wave `k` has `m k` units. -/
def fits (m : κ → ℕ) (N : ℕ) : Finset (κ → ℕ) := {n ∈ Fintype.piFinset fun _ => range (N + 1) | ∑ k, m k * n k = N}

theorem mem_fits (some : ∀ k, 1 ≤ m k) {N : ℕ} {n : κ → ℕ} : n ∈ fits m N ↔ ∑ k, m k * n k = N := by
  rw [fits, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun k => mem_range.mpr ?_, h⟩⟩
  have a := single_le_sum (f := fun k => m k * n k) (fun k _ => Nat.zero_le _) (mem_univ k)
  have b := Nat.le_mul_of_pos_left (n k) (some k)
  simp only at a
  omega

/-- A sum over all waves, with one of them set apart. -/
theorem apart_sum (b : κ) (n : κ → ℕ) : ∑ k, m k * n k = m b * n b + ∑ k ∈ univ.erase b, m k * n k := (add_sum_erase univ (fun k => m k * n k) (mem_univ b)).symm

/-- Patterns with a quantum of the lowest wave are patterns with one unit less and one more quantum. -/
theorem lift (some : ∀ k, 1 ≤ m k) (hb : m b = 1) (N : ℕ) : #{n ∈ fits m (N + 1) | n b ≠ 0} = #(fits m N) := by
  refine card_bij' (fun n _ => Function.update n b (n b - 1)) (fun n _ => Function.update n b (n b + 1)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_filter, mem_fits some, apart_sum b, hb] at hn
    show Function.update n b (n b - 1) ∈ _
    rw [mem_fits some, apart_sum b, hb, Function.update_self]
    have : ∑ k ∈ univ.erase b, m k * Function.update n b (n b - 1) k = ∑ k ∈ univ.erase b, m k * n k := sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
    rw [this]
    omega
  · intro n hn
    rw [mem_fits some, apart_sum b, hb] at hn
    show Function.update n b (n b + 1) ∈ _
    rw [mem_filter, mem_fits some, apart_sum b, hb, Function.update_self]
    have : ∑ k ∈ univ.erase b, m k * Function.update n b (n b + 1) k = ∑ k ∈ univ.erase b, m k * n k := sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
    rw [this]
    omega
  · intro n hn
    rw [mem_filter] at hn
    show Function.update (Function.update n b (n b - 1)) b (Function.update n b (n b - 1) b + 1) = n
    rw [Function.update_self, Function.update_idem, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn.2), Function.update_eq_self]
  · intro n _
    show Function.update (Function.update n b (n b + 1)) b (Function.update n b (n b + 1) b - 1) = n
    rw [Function.update_self, Function.update_idem, Nat.add_sub_cancel, Function.update_eq_self]

/-- **The trade.** In a pattern with no quantum in the lowest wave, `r` quanta of another wave can be changed into quanta of the lowest one. This leads to many patterns, and each pattern is reached from few. So patterns with no quantum in the lowest wave are rare if the energy is large. -/
theorem trade (some : ∀ k, 1 ≤ m k) (hb : m b = 1) {M : ℕ} (most : ∀ k, m k ≤ M) (N : ℕ) : N * #{n ∈ fits m N | n b = 0} ≤ M * (Fintype.card κ - 1) * #{n ∈ fits m N | n b ≠ 0} := by
  set A := {n ∈ fits m N | n b = 0} with hA
  set B := {n ∈ fits m N | n b ≠ 0} with hB
  let X : Finset (Σ _ : κ → ℕ, Σ _ : κ, ℕ) := A.sigma fun n => (univ.erase b).sigma fun k => Icc 1 (n k)
  have big : N * #A ≤ M * #X := by
    have : #X = ∑ n ∈ A, ∑ k ∈ univ.erase b, n k := by simp [X, card_sigma]
    rw [this, mul_sum, mul_comm N, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun n hn => ?_
    rw [hA, mem_filter, mem_fits some, apart_sum b, hn.2, mul_zero, zero_add] at hn
    rw [← hn.1, mul_sum]
    exact sum_le_sum fun k _ => Nat.mul_le_mul_right _ (most k)
  have key : ∀ (n : κ → ℕ) (k : κ) (r : ℕ), n b = 0 → k ≠ b → r ≤ n k → ∀ j, Function.update (Function.update n k (n k - r)) b (m k * r) j + (if j = k then r else 0) = n j + if j = b then m k * r else 0 := fun n k r n0 kb rn j => by
    by_cases jb : j = b
    · subst jb
      rw [Function.update_self, if_neg kb.symm, if_pos rfl, n0, add_zero, zero_add]
    · rw [Function.update_of_ne jb, if_neg jb]
      by_cases jk : j = k
      · subst jk
        rw [Function.update_self, if_pos rfl]
        omega
      · rw [Function.update_of_ne jk, if_neg jk]
  have mem : ∀ y ∈ X, (∑ k, m k * y.1 k = N ∧ y.1 b = 0) ∧ y.2.1 ≠ b ∧ 1 ≤ y.2.2 ∧ y.2.2 ≤ y.1 y.2.1 := fun y hy => by
    simp only [X, mem_sigma, hA, mem_filter, mem_fits some, mem_erase, mem_univ, and_true, mem_Icc] at hy
    exact hy
  have small : #X ≤ #(B ×ˢ univ.erase b) := by
    refine card_le_card_of_injOn (fun y => (Function.update (Function.update y.1 y.2.1 (y.1 y.2.1 - y.2.2)) b (m y.2.1 * y.2.2), y.2.1)) ?_ ?_
    · rintro ⟨n, k, r⟩ hy
      obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := mem _ hy
      simp only at h1 h2 h3 h4 h5
      have e := sum_congr (rfl : (univ : Finset κ) = univ) fun j _ => congrArg (m j * ·) (key n k r h2 h3 h5 j)
      simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, if_true, hb, one_mul, h1] at e
      refine mem_coe.mpr (mem_product.mpr ⟨?_, mem_erase.mpr ⟨h3, mem_univ _⟩⟩)
      rw [hB, mem_filter, mem_fits some]
      refine ⟨Nat.add_right_cancel e, ?_⟩
      show Function.update _ b _ b ≠ 0
      rw [Function.update_self]
      exact Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.mp (some k)) (Nat.one_le_iff_ne_zero.mp h4)
    · rintro ⟨n, k, r⟩ hy ⟨n', k', r'⟩ hy' e
      obtain ⟨⟨-, h2⟩, h3, -, h5⟩ := mem _ hy
      obtain ⟨⟨-, h2'⟩, h3', -, h5'⟩ := mem _ hy'
      simp only [Prod.mk.injEq] at e h2 h3 h5 h2' h3' h5'
      obtain ⟨e1, rfl⟩ := e
      have e2 := congrFun e1 b
      rw [Function.update_self, Function.update_self] at e2
      obtain rfl := Nat.eq_of_mul_eq_mul_left (some k) e2
      have : n = n' := funext fun j => by
        have a1 := key n k r h2 h3 h5 j
        have a2 := key n' k r h2' h3 h5' j
        rw [e1] at a1
        omega
      rw [this]
  rw [card_product, card_erase_of_mem (mem_univ b), card_univ] at small
  calc _ ≤ M * #X := big
    _ ≤ M * (#B * (Fintype.card κ - 1)) := Nat.mul_le_mul_left _ small
    _ = _ := by ring

/-- **Few patterns lack quanta.** `C` is the highest frequency, in units of the lowest one, times the number of the other waves. -/
theorem few (some : ∀ k, 1 ≤ m k) (hb : m b = 1) {M : ℕ} (most : ∀ k, m k ≤ M) (N J : ℕ) : (#(fits m (N + J)) - #(fits m N) : ℝ) * (N + M * (Fintype.card κ - 1 : ℕ)) ≤ J * (M * (Fintype.card κ - 1 : ℕ)) * #(fits m (N + J)) := by
  set C : ℝ := M * (Fintype.card κ - 1 : ℕ) with hC
  have C0 : 0 ≤ C := by positivity
  have split : ∀ N, (#(fits m (N + 1)) : ℝ) = #(fits m N) + #{n ∈ fits m (N + 1) | n b = 0} := fun N => by
    rw [← lift some hb N, add_comm (#_ : ℝ)]
    exact_mod_cast (filter_card_add_filter_neg_card_eq_card (s := fits m (N + 1)) fun n => n b = 0).symm
  have one : ∀ N, (#(fits m (N + 1)) - #(fits m N) : ℝ) * (N + 1 + C) ≤ C * #(fits m (N + 1)) := fun N => by
    have t := trade some hb most (N + 1)
    rw [lift some hb] at t
    have t' : ((N + 1 : ℕ) : ℝ) * #{n ∈ fits m (N + 1) | n b = 0} ≤ C * #(fits m N) := by rw [hC]; exact_mod_cast t
    have s := split N
    push_cast at t'
    rw [s]
    linarith
  have up : ∀ N, (#(fits m N) : ℝ) ≤ #(fits m (N + 1)) := fun N => by rw [split]; linarith [Nat.cast_nonneg (α := ℝ) #{n ∈ fits m (N + 1) | n b = 0}]
  induction J with
  | zero => simp
  | succ J ih =>
    have o := one (N + J)
    have u := up (N + J)
    rw [← add_assoc]
    have p : (0 : ℝ) ≤ #(fits m (N + J + 1)) - #(fits m (N + J)) := sub_nonneg.mpr u
    have J0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    push_cast at o ⊢
    have g : (J : ℝ) * C * #(fits m (N + J)) ≤ J * C * #(fits m (N + J + 1)) := mul_le_mul_of_nonneg_left u (mul_nonneg J0 C0)
    nlinarith [mul_nonneg p J0]

end patterns

section states
variable {κ : Type*} [Countable κ] {w : κ → ℝ} {E : ℝ}

/-- The law of a field alone, with nothing else in the universe. -/
noncomputable abbrev alone (w : κ → ℝ) : ℝ → Field κ ℂ ≃ₗᵢ[ℂ] Field κ ℂ := law w fun _ => LinearIsometryEquiv.refl ℂ ℂ

theorem turn_same {a b : ℝ} (h : ∀ t, turn (a * t) = turn (b * t)) : a = b := by
  by_contra ne
  have d : a - b ≠ 0 := sub_ne_zero.mpr ne
  have e := h (Real.pi / (a - b))
  have : turn (a * (Real.pi / (a - b))) = turn (b * (Real.pi / (a - b))) * turn Real.pi := by
    rw [← turn_add]
    congr 1
    field_simp
    ring
  rw [e] at this
  have p : turn Real.pi = -1 := by rw [turn, Complex.exp_pi_mul_I]
  rw [p, mul_neg_one] at this
  have z : turn (b * (Real.pi / (a - b))) = 0 := by linear_combination (1 / 2 : ℂ) * this
  have n := turn_norm (b * (Real.pi / (a - b)))
  rw [z, norm_zero] at n
  exact zero_ne_one n

/-- A state of the field has the energy `E` if all its patterns have it. -/
theorem in_shell {f : Field κ ℂ} : f ∈ shell (alone w) E ↔ ∀ n, f n ≠ 0 → energy w n = E := by
  have at_law : ∀ t n, alone w t f n = turn (-energy w n * t) * f n := fun t n => by
    show law w (fun _ => LinearIsometryEquiv.refl ℂ ℂ) t f n = _
    rw [law, swing_at]
    rfl
  constructor
  · intro h n hn
    refine neg_injective (turn_same fun t => ?_)
    have := congrArg (fun g : Field κ ℂ => g n) (h t)
    simp only at this
    rw [at_law, at_smul, smul_eq_mul] at this
    exact mul_right_cancel₀ hn this
  · intro h t
    refine same fun n => ?_
    rw [at_law, at_smul, smul_eq_mul]
    by_cases hn : f n = 0
    · rw [hn, mul_zero, mul_zero]
    · rw [h n hn]

/-- **For a field alone, the independent states with one energy are the patterns with this energy.** -/
theorem as_patterns (A : Finset (κ →₀ ℕ)) (hA : ∀ n, n ∈ A ↔ energy w n = E) : FiniteDimensional ℂ (shell (alone w) E) ∧ states (alone w) E = #A := by
  classical
  let g : shell (alone w) E →ₗ[ℂ] (A → ℂ) := { toFun := fun f n => (f : Field κ ℂ) n, map_add' := fun f h => funext fun n => at_add _ _ _, map_smul' := fun c f => funext fun n => at_smul _ _ _ }
  have inj : Function.Injective g := fun f h e => Subtype.ext (same fun n => by
    by_cases hn : n ∈ A
    · exact congrFun e ⟨n, hn⟩
    · have z : ∀ u : shell (alone w) E, (u : Field κ ℂ) n = 0 := fun u => by
        by_contra c
        exact hn ((hA n).mpr (in_shell.mp u.2 n c))
      rw [z, z])
  have val : ∀ (v : A → ℂ) (n : κ →₀ ℕ), (∑ a : A, only (a : κ →₀ ℕ) (v a) : Field κ ℂ) n = if h : n ∈ A then v ⟨n, h⟩ else 0 := fun v n => by
    have : ∀ s : Finset A, (∑ a ∈ s, only (a : κ →₀ ℕ) (v a) : Field κ ℂ) n = ∑ a ∈ s, if n = a then v a else 0 := fun s => by
      induction s using Finset.induction_on with
      | empty => rw [sum_empty, sum_empty]; exact MeasureTheory.Measure.ae_count_iff.mp (MeasureTheory.Lp.coeFn_zero ℂ 2 MeasureTheory.Measure.count) n
      | insert a s ha ih => rw [sum_insert ha, sum_insert ha, at_add, ih, only_at]
    rw [this]
    split_ifs with h
    · rw [sum_eq_single ⟨n, h⟩ (fun b _ hb => if_neg fun e => hb (Subtype.ext e.symm)) (fun h' => absurd (mem_univ _) h'), if_pos rfl]
    · exact sum_eq_zero fun a _ => if_neg fun e => h (by rw [e]; exact a.2)
  have sur : Function.Surjective g := fun v => ⟨⟨∑ a : A, only (a : κ →₀ ℕ) (v a), in_shell.mpr fun n hn => (hA n).mp (by
    by_contra c
    exact hn (by rw [val, dif_neg c]))⟩, funext fun n => by
      show (∑ a : A, only (a : κ →₀ ℕ) (v a) : Field κ ℂ) n = v n
      rw [val, dif_pos n.2]⟩
  let e := LinearEquiv.ofBijective g ⟨inj, sur⟩
  refine ⟨LinearEquiv.finiteDimensional e.symm, ?_⟩
  rw [states, e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end states

section light
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {m : κ → ℕ} {j k : κ}

omit [DecidableEq κ] in
/-- The energy of a pattern if all frequencies are multiples of `u`. -/
theorem energy_units (m : κ → ℕ) (u : ℝ) (n : κ →₀ ℕ) : energy (fun i => m i * u) n = (∑ i, m i * n i : ℕ) * u := by
  rw [energy, Finsupp.sum_fintype _ _ fun i => by simp, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- **The number of independent states with `N` units of energy.** -/
theorem number (some : ∀ i, 1 ≤ m i) {u : ℝ} (u0 : u ≠ 0) (N : ℕ) : FiniteDimensional ℂ (shell (alone fun i => m i * u) (N * u)) ∧ states (alone fun i => m i * u) (N * u) = #(fits m N) := by
  have := as_patterns (w := fun i => m i * u) (E := N * u) ((fits m N).map Finsupp.equivFunOnFinite.symm.toEmbedding) fun n => by
    rw [energy_units, mul_left_inj' u0, Nat.cast_inj, mem_map_equiv, mem_fits some]
    rfl
  rwa [card_map] at this

omit [Fintype κ] [DecidableEq κ] in
/-- To take a quantum out of one wave, and one out of another wave. -/
theorem two_waves (jk : j ≠ k) : Apart 0 (Finsupp.single j 1) 0 (Finsupp.single k 1) := by
  have z : ∀ r : κ →₀ ℕ, Alien 0 r := fun r i => Or.inl rfl
  refine ⟨z _, z _, z _, (z _).symm, fun i => ?_, z _⟩
  by_cases e : j = i
  · right; subst e; exact Finsupp.single_eq_of_ne jk
  · left; exact Finsupp.single_eq_of_ne (Ne.symm e)

/-- **Light between two mirrors is full of clocks.** There are finitely many waves. Their frequencies are whole multiples of the lowest one, `u`, and at most `M u`. Two of the waves, `j` and `k`, have the lowest frequency, for instance the two polarisations. There is nothing else. Look at all states of length one with the energy `(N + L + K) u`. None of them ever changes. The share of them that are not mixtures of histories with `K` moments, up to `x`, in which the two waves are clocks that show the same time, is at most `(L + K) C / ((N + C) x ^ 4)`. Here `C` is `M` times the number of the other waves. So for a large energy nearly every unchanging state contains these clocks. -/
theorem light {T : ℝ} [Fact (0 < T)] (some : ∀ i, 1 ≤ m i) {M : ℕ} (most : ∀ i, m i ≤ M) (jk : j ≠ k) (hj : m j = 1) (hk : m k = 1) {u : ℝ} (u0 : u ≠ 0) {K L : ℕ} (hK : K ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 4) (many : 5 * K ^ 2 / x ^ 3 ≤ L) (round : ∃ z : ℤ, -u * T = 2 * Real.pi * z) (N : ℕ)
    [FiniteDimensional ℂ (shell (alone fun i => m i * u) ((N + (L + K) : ℕ) * u))] {Ψ : shell (alone fun i => m i * u) ((N + (L + K) : ℕ) * u)} (one : ‖Ψ‖ = 1) :
    share Ψ (fun v => ¬ Mixture (alone fun i => m i * u) (hand j) (hand k) T (-u) v K L x) ≤ (L + K) * (M * (Fintype.card κ - 1 : ℕ)) / ((N + M * (Fintype.card κ - 1 : ℕ)) * x ^ 4) := by
  have n0 : Ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [one]; exact one_ne_zero)
  haveI : Nontrivial (shell (alone fun i => m i * u) ((N + (L + K) : ℕ) * u)) := ⟨Ψ, 0, n0⟩
  have A0 : (0 : ℝ) < #(fits m (N + (L + K))) := by
    rw [← (number some u0 (N + (L + K))).2, states]
    exact_mod_cast Module.finrank_pos
  set w : κ → ℝ := fun i => m i * u with hw
  have e0 : energy w 0 = 0 := Finsupp.sum_zero_index
  have e1 : ∀ i, m i = 1 → energy w (Finsupp.single i 1) = u := fun i hi => by rw [energy_one, hw]; simp [hi]
  have r1 : energy w 0 - energy w (Finsupp.single j 1) = -u := by rw [e0, e1 j hj, zero_sub]
  have r2 : energy w 0 - energy w (Finsupp.single k 1) = -u := by rw [e0, e1 k hk, zero_sub]
  have c := common (W := ℂ) (w := w) (E := (N + (L + K) : ℕ) * u) (fun _ => LinearIsometryEquiv.refl ℂ ℂ) (two_waves jk) (by rw [r1, r2]) (by rw [r1]; exact neg_ne_zero.mpr u0) one (by rwa [r1]) hK x0 x1 many
  rw [r1, zero_add, e1 k hk] at c
  have down : ((N + (L + K) : ℕ) : ℝ) * u - (L + K) * u = N * u := by push_cast; ring
  rw [down, (number some u0 N).2, (number some u0 (N + (L + K))).2] at c
  refine c.trans ?_
  have f := few some hj most N (L + K)
  have card : 1 ≤ Fintype.card κ - 1 := by
    have := Fintype.one_lt_card_iff.mpr ⟨j, k, jk⟩
    omega
  have C0 : (0 : ℝ) < M * (Fintype.card κ - 1 : ℕ) := by
    have := (some j).trans (most j)
    have : 0 < M * (Fintype.card κ - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  set C : ℝ := M * (Fintype.card κ - 1 : ℕ)
  have NC : (0 : ℝ) < N + C := by positivity
  rw [← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [one_sub_div A0.ne', div_le_div_iff₀ A0 NC]
  push_cast at f ⊢
  exact f

end light

#print axioms mem_fits
#print axioms apart_sum
#print axioms lift
#print axioms trade
#print axioms few
#print axioms turn_same
#print axioms in_shell
#print axioms as_patterns
#print axioms energy_units
#print axioms number
#print axioms two_waves
#print axioms light
end Overtones
