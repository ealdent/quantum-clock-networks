import Pinned

/- **Comparisons that are nearly the same fix nearly the same time.** Measured comparisons are never exactly equal to those of a model. This page takes two universes without change whose comparisons of clocks, up to a certain length, differ by at most `η`. It bounds how much anything that a comparison shows between two moments can differ. -/
namespace Closely
open scoped InnerProductSpace ComplexConjugate
open Same Accord Instants OneTime ContinuousLinearMap Pinned

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*}

/-- The word that applies the hands `f 0`, `f 1`, and so on, and no adjoint. -/
def hands {l : ℕ} (f : Fin l → ι) : List (ι × Bool) := List.ofFn fun k => (f k, false)

theorem hands_cons {l : ℕ} (i : ι) (f : Fin l → ι) : hands (Fin.cons i f : Fin (l + 1) → ι) = (i, false) :: hands f := by
  simp [hands, List.ofFn_succ]

theorem hands_length {l : ℕ} (f : Fin l → ι) : (hands f).length = l := by simp [hands]

theorem excess_cons (q : ι × Bool) (w : List (ι × Bool)) : excess (q :: w) = (if q.2 then (-1 : ℤ) else 1) + excess w := by simp [excess]

theorem excess_hands : ∀ {l : ℕ} (f : Fin l → ι), excess (hands f) = l
  | 0, f => by simp [hands, excess]
  | l + 1, f => by
    rw [← Fin.cons_self_tail f, hands_cons, excess_cons, excess_hands]
    push_cast
    simp [add_comm]

theorem excess_append (u w : List (ι × Bool)) : excess (u ++ w) = excess u + excess w := by simp [excess]

theorem excess_back (w : List (ι × Bool)) : excess (back w) = -excess w := by
  induction w with
  | nil => simp [back, excess]
  | cons q w ih =>
    have e : back (q :: w) = back w ++ [(q.1, !q.2)] := by simp [back]
    rw [e, excess_append, ih, excess_cons q w]
    obtain ⟨j, _ | _⟩ := q <;> simp [excess]

theorem back_length (w : List (ι × Bool)) : (back w).length = w.length := by simp [back]

theorem word_small {a : ι → V →L[ℂ] V} (small : ∀ i, ‖a i‖ ≤ 1) (w : List (ι × Bool)) : ‖word a w‖ ≤ 1 := by
  induction w with
  | nil => simpa [word] using ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := V)
  | cons q w ih =>
    have e : word a (q :: w) = letter a q * word a w := by simp [word]
    have l : ‖letter a q‖ ≤ 1 := by
      obtain ⟨j, _ | _⟩ := q
      · simpa [letter] using small j
      · simpa [letter] using small j
    rw [e]
    exact (norm_mul_le _ _).trans (mul_le_one₀ l (norm_nonneg _) ih)

variable [Fintype ι]

/-- A power of the average hand is the average of all words of that many hands. -/
theorem pow_words (a : ι → V →L[ℂ] V) (l : ℕ) (v : V) : (mean a ^ l) v = ((Fintype.card ι : ℂ)⁻¹) ^ l • ∑ f : Fin l → ι, word a (hands f) v := by
  induction l with
  | zero => simp [hands, word]
  | succ l ih =>
    have e : ∑ g : Fin (l + 1) → ι, word a (hands g) v = ∑ i, ∑ f : Fin l → ι, a i (word a (hands f) v) := by
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (l + 1) => ι), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ => ?_
      show word a (hands (Fin.cons i f : Fin (l + 1) → ι)) v = _
      rw [hands_cons, word_cons]
      simp [letter]
    rw [Unaided.pow_next, ih, map_smul, mean_apply, e, pow_succ, mul_smul]
    simp only [map_sum]

/-- What a word shows between two powers of the average hand is an average of what longer words show in the state. -/
theorem expect (a : ι → V →L[ℂ] V) (Ψ : V) (x : List (ι × Bool)) (l k : ℕ) :
    ⟪(mean a ^ l) Ψ, word a x ((mean a ^ k) Ψ)⟫_ℂ = ((Fintype.card ι : ℂ)⁻¹) ^ l * ((Fintype.card ι : ℂ)⁻¹) ^ k * ∑ f : Fin l → ι, ∑ g : Fin k → ι, ⟪Ψ, word a (back (hands f) ++ (x ++ hands g)) Ψ⟫_ℂ := by
  have t : ∀ (f : Fin l → ι) (g : Fin k → ι), ⟪word a (hands f) Ψ, word a x (word a (hands g) Ψ)⟫_ℂ = ⟪Ψ, word a (back (hands f) ++ (x ++ hands g)) Ψ⟫_ℂ := fun f g => by
    rw [word_back, word_append, word_append]
  rw [pow_words, pow_words, map_smul, inner_smul_left, inner_smul_right, map_sum, sum_inner]
  simp only [inner_sum, t, map_pow, map_inv₀, Complex.conj_natCast]
  ring

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
variable {go : ℝ → V ≃ₗᵢ[ℂ] V} {a : ι → V →L[ℂ] V} {Ψ : V} {go' : ℝ → V' ≃ₗᵢ[ℂ] V'} {a' : ι → V' →L[ℂ] V'} {Ψ' : V'} {ω η : ℝ} {L : ℕ}

omit [Fintype ι] in
/-- If the comparisons differ by at most `η`, then all words do, since the other words show nothing on both sides. -/
theorem every (h : Unchanging go a (fun _ t => turn (ω * t)) (fun _ => 1) Ψ) (h' : Unchanging go' a' (fun _ t => turn (ω * t)) (fun _ => 1) Ψ') (runs : ω ≠ 0)
    (near : ∀ w, Pinned.Balanced w → w.length ≤ L → ‖⟪Ψ, word a w Ψ⟫_ℂ - ⟪Ψ', word a' w Ψ'⟫_ℂ‖ ≤ η) (w : List (ι × Bool)) (hw : w.length ≤ L) : ‖⟪Ψ, word a w Ψ⟫_ℂ - ⟪Ψ', word a' w Ψ'⟫_ℂ‖ ≤ η := by
  by_cases b : Pinned.Balanced w
  · exact near w b hw
  · rw [quiet h runs b, quiet h' runs b, sub_self, norm_zero]
    exact (norm_nonneg _).trans (near [] (by simp [Pinned.Balanced, excess]) (Nat.zero_le _))

/-- A comparison shows nothing between two different powers of the average hand. -/
theorem off (h : Unchanging go a (fun _ t => turn (ω * t)) (fun _ => 1) Ψ) (runs : ω ≠ 0) {x : List (ι × Bool)} (hx : Pinned.Balanced x) {l k : ℕ} (ne : l ≠ k) :
    ⟪(mean a ^ l) Ψ, word a x ((mean a ^ k) Ψ)⟫_ℂ = 0 := by
  rw [expect]
  have z : ∀ (f : Fin l → ι) (g : Fin k → ι), ⟪Ψ, word a (back (hands f) ++ (x ++ hands g)) Ψ⟫_ℂ = 0 := fun f g => quiet h runs fun b => by
    rw [Pinned.Balanced, excess_append, excess_append, excess_back, excess_hands, excess_hands, hx] at b
    omega
  simp [z]

/-- What a word shows between two powers of the average hand differs by at most `η` between the two universes. -/
theorem power_near [Nonempty ι] (h : Unchanging go a (fun _ t => turn (ω * t)) (fun _ => 1) Ψ) (h' : Unchanging go' a' (fun _ t => turn (ω * t)) (fun _ => 1) Ψ') (runs : ω ≠ 0)
    (near : ∀ w, Pinned.Balanced w → w.length ≤ L → ‖⟪Ψ, word a w Ψ⟫_ℂ - ⟪Ψ', word a' w Ψ'⟫_ℂ‖ ≤ η) (x : List (ι × Bool)) {l k : ℕ} (hL : l + x.length + k ≤ L) :
    ‖⟪(mean a ^ l) Ψ, word a x ((mean a ^ k) Ψ)⟫_ℂ - ⟪(mean a' ^ l) Ψ', word a' x ((mean a' ^ k) Ψ')⟫_ℂ‖ ≤ η := by
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have s : ‖∑ f : Fin l → ι, ∑ g : Fin k → ι, (⟪Ψ, word a (back (hands f) ++ (x ++ hands g)) Ψ⟫_ℂ - ⟪Ψ', word a' (back (hands f) ++ (x ++ hands g)) Ψ'⟫_ℂ)‖ ≤ (Fintype.card ι : ℝ) ^ l * ((Fintype.card ι : ℝ) ^ k * η) := by
    calc _ ≤ ∑ _f : Fin l → ι, ∑ _g : Fin k → ι, η := (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ =>
          every h h' runs near _ (by rw [List.length_append, List.length_append, back_length, hands_length, hands_length]; omega)))
      _ = _ := by simp
  rw [expect, expect, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, Complex.norm_natCast]
  calc _ ≤ ((Fintype.card ι : ℝ)⁻¹) ^ l * ((Fintype.card ι : ℝ)⁻¹) ^ k * ((Fintype.card ι : ℝ) ^ l * ((Fintype.card ι : ℝ) ^ k * η)) := mul_le_mul_of_nonneg_left s (by positivity)
    _ = ((Fintype.card ι : ℝ)⁻¹ ^ l * (Fintype.card ι : ℝ) ^ l) * ((Fintype.card ι : ℝ)⁻¹ ^ k * (Fintype.card ι : ℝ) ^ k) * η := by ring
    _ = η := by rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ p.ne', one_pow, one_pow, one_mul, one_mul]

omit [CompleteSpace V] [Fintype ι] in
/-- What `X` shows between two moments, if it shows nothing between different steps of the hand `M`. -/
theorem gram (X M : V →L[ℂ] V) (Ψ : V) (K : ℕ) (z z' : ℂ) (off : ∀ l k, l ≠ k → ⟪(M ^ l) Ψ, X ((M ^ k) Ψ)⟫_ℂ = 0) :
    ⟪instant M Ψ K z, X (instant M Ψ K z')⟫_ℂ = (K : ℂ)⁻¹ * ∑ l ∈ Finset.range K, (z * conj z') ^ l * ⟪rung M Ψ l, X (rung M Ψ l)⟫_ℂ := by
  have r : (((√K)⁻¹ : ℝ) : ℂ) * (((√K)⁻¹ : ℝ) : ℂ) = (K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg K)]
    push_cast
    rfl
  have o : ∀ l k, l ≠ k → ⟪rung M Ψ l, X (rung M Ψ k)⟫_ℂ = 0 := fun l k ne => by
    rw [rung, rung, map_smul, inner_smul_left, inner_smul_right, off l k ne, mul_zero, mul_zero]
  rw [instant, instant, map_smul, inner_smul_left, inner_smul_right, map_sum, sum_inner, Complex.conj_ofReal, ← mul_assoc, r]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [inner_sum, Finset.sum_eq_single l]
  · rw [map_smul, inner_smul_left, inner_smul_right, map_pow, Complex.conj_conj, mul_pow]
    ring
  · intro k _ hk
    rw [map_smul, inner_smul_left, inner_smul_right, o l k hk.symm, mul_zero, mul_zero]
  · exact fun h => absurd hl h

/-- Two ratios are near each other if their parts are. -/
theorem ratio {x x' : ℂ} {N N' m : ℝ} (m0 : 0 < m) (hN : m ^ 2 ≤ N) (hx : ‖x - x'‖ ≤ η) (hNN : |N - N'| ≤ η) (hx' : ‖x'‖ ≤ N') : ‖x / (N : ℂ) - x' / (N' : ℂ)‖ ≤ 2 * η / m ^ 2 := by
  have N0 : 0 < N := (by positivity : (0 : ℝ) < m ^ 2).trans_le hN
  have η0 : 0 ≤ η := (norm_nonneg _).trans hx
  have q : ‖x' / (N' : ℂ)‖ ≤ 1 := by
    rcases (norm_nonneg x').trans hx' |>.eq_or_lt with z | z
    · simp [← z]
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg z.le]
      exact (div_le_one z).mpr hx'
  have e : x / (N : ℂ) - x' / (N' : ℂ) = ((x - x') + x' / (N' : ℂ) * ((N' : ℂ) - N)) / (N : ℂ) := by
    have n : (N : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
    rcases (norm_nonneg x').trans hx' |>.eq_or_lt with z | z
    · have : x' = 0 := by rw [← norm_le_zero_iff]; rw [← z] at hx'; exact hx'
      simp [this]
    · have n' : (N' : ℂ) ≠ 0 := by exact_mod_cast z.ne'
      field_simp
      ring
  have d : ‖(N' : ℂ) - N‖ ≤ η := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact hNN
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg N0.le]
  have t : ‖(x - x') + x' / (N' : ℂ) * ((N' : ℂ) - N)‖ ≤ 2 * η := by
    calc _ ≤ ‖x - x'‖ + ‖x' / (N' : ℂ)‖ * ‖(N' : ℂ) - N‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ η + 1 * η := add_le_add hx (mul_le_mul q d (norm_nonneg _) zero_le_one)
      _ = 2 * η := by ring
  exact (div_le_div_of_nonneg_right t N0.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hN)

omit [CompleteSpace V] [Fintype ι] in
theorem rung_shows (X M : V →L[ℂ] V) (Ψ : V) (l : ℕ) : ⟪rung M Ψ l, X (rung M Ψ l)⟫_ℂ = ⟪(M ^ l) Ψ, X ((M ^ l) Ψ)⟫_ℂ / ((‖(M ^ l) Ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [rung, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast
  rw [div_eq_mul_inv, pow_two, mul_inv]
  ring

/-- **Nearly the same comparisons give nearly the same time.** Take two universes without change with clocks of the same names and hands that turn at the rate `ω`. Let `x` be any comparison of clocks, and let all comparisons of at most `2 (K - 1)` letters more than `x` show the same in both universes up to `η`. In the first universe let the steps of the common hand have a length of at least `m`. Then what `x` shows between any two of the `K` moments differs between the two universes by at most `2 η / m²`. For the empty `x` these are the inner products of the moments themselves. Nothing is asked of the second universe but that its hands have size at most one. -/
theorem nearly [Nonempty ι] (h : Unchanging go a (fun _ t => turn (ω * t)) (fun _ => 1) Ψ) (h' : Unchanging go' a' (fun _ t => turn (ω * t)) (fun _ => 1) Ψ') (runs : ω ≠ 0)
    (small' : ∀ i, ‖a' i‖ ≤ 1) {x : List (ι × Bool)} (hx : Pinned.Balanced x) {K : ℕ} (hK : K ≠ 0)
    (near : ∀ w, Pinned.Balanced w → w.length ≤ 2 * (K - 1) + x.length → ‖⟪Ψ, word a w Ψ⟫_ℂ - ⟪Ψ', word a' w Ψ'⟫_ℂ‖ ≤ η)
    {m : ℝ} (m0 : 0 < m) (low : ∀ l < K, m ≤ ‖(mean a ^ l) Ψ‖) (θ θ' : ℝ) :
    ‖⟪moment a Ψ K θ, word a x (moment a Ψ K θ')⟫_ℂ - ⟪moment a' Ψ' K θ, word a' x (moment a' Ψ' K θ')⟫_ℂ‖ ≤ 2 * η / m ^ 2 := by
  have k0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have each : ∀ l ∈ Finset.range K, ‖⟪rung (mean a) Ψ l, word a x (rung (mean a) Ψ l)⟫_ℂ - ⟪rung (mean a') Ψ' l, word a' x (rung (mean a') Ψ' l)⟫_ℂ‖ ≤ 2 * η / m ^ 2 := fun l hl => by
    have hl' := Finset.mem_range.mp hl
    rw [rung_shows, rung_shows]
    refine ratio m0 (pow_le_pow_left₀ m0.le (low l hl') 2) (power_near h h' runs near x (by omega)) ?_ ?_
    · have := power_near h h' runs near [] (l := l) (k := l) (by simp; omega)
      have w1 : ∀ v : V, word a [] v = v := fun v => by simp [word]
      have w2 : ∀ v : V', word a' [] v = v := fun v => by simp [word]
      rw [w1, w2, Compared.nsq, Compared.nsq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
      exact this
    · calc _ ≤ ‖(mean a' ^ l) Ψ'‖ * ‖word a' x ((mean a' ^ l) Ψ')‖ := norm_inner_le_norm _ _
        _ ≤ ‖(mean a' ^ l) Ψ'‖ * (1 * ‖(mean a' ^ l) Ψ'‖) := mul_le_mul_of_nonneg_left ((word a' x).le_of_opNorm_le (word_small small' x) _) (norm_nonneg _)
        _ = _ := by ring
  have u1 : ∀ l : ℕ, ‖(turn θ * conj (turn θ')) ^ l‖ = 1 := fun l => by rw [norm_pow, norm_mul, RCLike.norm_conj, turn_norm, turn_norm, one_mul, one_pow]
  rw [moment, moment, moment, moment, gram _ _ _ _ _ _ fun l k ne => off h runs hx ne, gram _ _ _ _ _ _ fun l k ne => off h' runs hx ne, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ k0]
  calc _ ≤ ∑ l ∈ Finset.range K, ‖(turn θ * conj (turn θ')) ^ l * (⟪rung (mean a) Ψ l, word a x (rung (mean a) Ψ l)⟫_ℂ - ⟪rung (mean a') Ψ' l, word a' x (rung (mean a') Ψ' l)⟫_ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _l ∈ Finset.range K, 2 * η / m ^ 2 := Finset.sum_le_sum fun l hl => by rw [norm_mul, u1, one_mul]; exact each l hl
    _ = _ := by simp

section case
open Unaided Nochoice Histories Anyhow
variable {Φ : V}

omit [Fintype ι] in
/-- Hands that are numbers of size one: a word of them is a number. -/
theorem word_number (φ : ℝ) (w : List (ι × Bool)) : word (fun _ : ι => turn φ • (1 : V →L[ℂ] V)) w = turned (fun (_ : ι) (t : ℝ) => turn (φ * t)) w 1 • (1 : V →L[ℂ] V) := by
  have a1 : adjoint (turn φ • (1 : V →L[ℂ] V)) = conj (turn φ) • (1 : V →L[ℂ] V) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_one]
    rfl
  induction w with
  | nil => simp [word, turned]
  | cons q w ih =>
    have e : word (fun _ : ι => turn φ • (1 : V →L[ℂ] V)) (q :: w) = letter (fun _ : ι => turn φ • (1 : V →L[ℂ] V)) q * word (fun _ : ι => turn φ • (1 : V →L[ℂ] V)) w := by simp [word]
    have t : turned (fun (_ : ι) (t : ℝ) => turn (φ * t)) (q :: w) 1 = (if q.2 then conj (turn (φ * 1)) else turn (φ * 1)) * turned (fun (_ : ι) (t : ℝ) => turn (φ * t)) w 1 := by simp [turned]
    rw [e, ih, t]
    obtain ⟨j, _ | _⟩ := q
    · simp [letter, smul_smul, mul_comm]
    · simp [letter, a1, smul_smul, mul_comm]

omit [Fintype ι] in
theorem number_balanced (φ : ℝ) {w : List (ι × Bool)} (hw : Pinned.Balanced w) (v : V) : word (fun _ : ι => turn φ • (1 : V →L[ℂ] V)) w v = v := by
  rw [word_number, turned_eq, hw]
  simp [turn]

/-- **A case for `nearly` and for `Pinned.fixed`.** Build two universes from one state: in one every hand is the number `turn φ`, in the other the number `turn ψ`, so the zero points of the clocks differ. Both are universes without change, every comparison shows the same in both, the hands have size at most one, and every step of the common hand has length one. So all hypotheses hold together, with `η = 0` and `m = 1`. -/
theorem case [Nonempty ι] (one : ‖Φ‖ = 1) (runs : ω ≠ 0) (φ ψ : ℝ) :
    Unchanging (Anyhow.go (idle ℝ V)) (hand ω fun _ : ι => turn φ • (1 : V →L[ℂ] V)) (fun _ t => turn (ω * t)) (fun _ => 1) (all Φ) ∧
      Unchanging (Anyhow.go (idle ℝ V)) (hand ω fun _ : ι => turn ψ • (1 : V →L[ℂ] V)) (fun _ t => turn (ω * t)) (fun _ => 1) (all Φ) ∧
      (∀ w, Pinned.Balanced w → ⟪all Φ, word (hand ω fun _ : ι => turn φ • (1 : V →L[ℂ] V)) w (all Φ)⟫_ℂ = ⟪all Φ, word (hand ω fun _ : ι => turn ψ • (1 : V →L[ℂ] V)) w (all Φ)⟫_ℂ) ∧
      (∀ i, ‖hand ω (fun _ : ι => turn ψ • (1 : V →L[ℂ] V)) i‖ ≤ 1) ∧
      ∀ l, 1 ≤ ‖(mean (hand ω fun _ : ι => turn φ • (1 : V →L[ℂ] V)) ^ l) (all Φ)‖ := by
  have b1 := built (ω := ω) (b := fun _ : ι => turn φ • (1 : V →L[ℂ] V)) one runs
  have b2 := built (ω := ω) (b := fun _ : ι => turn ψ • (1 : V →L[ℂ] V)) one runs
  refine ⟨b1.1, b2.1, fun w hw => by rw [b1.2 w hw, b2.2 w hw, number_balanced φ hw, number_balanced ψ hw], fun i => ?_, fun l => ?_⟩
  · refine (spun_small (fun t => turn_norm _) _).trans ?_
    rw [norm_smul, turn_norm, one_mul]
    exact ContinuousLinearMap.norm_id_le
  · have n : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := ι)
    have m : mean (fun _ : ι => turn φ • (1 : V →L[ℂ] V)) = turn φ • (1 : V →L[ℂ] V) := by
      rw [mean, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ n, one_smul]
    have p : ∀ l : ℕ, ((turn φ • (1 : V →L[ℂ] V)) ^ l) Φ = turn φ ^ l • Φ := fun l => by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Unaided.pow_next, ih, pow_succ', mul_smul]
        simp only [map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
        exact smul_comm _ _ _
    rw [mean_hand, steps_norm, m, p, norm_smul, norm_pow, turn_norm, one_pow, one_mul, one]
end case

#print axioms hands_cons
#print axioms hands_length
#print axioms excess_cons
#print axioms excess_hands
#print axioms excess_append
#print axioms excess_back
#print axioms back_length
#print axioms word_small
#print axioms pow_words
#print axioms expect
#print axioms every
#print axioms off
#print axioms power_near
#print axioms gram
#print axioms ratio
#print axioms rung_shows
#print axioms nearly
#print axioms word_number
#print axioms number_balanced
#print axioms case
end Closely
