import Clocksagree

/- **One question, many stories.** Two waves and the rest of the world are in a state with one exact energy. Both waves are asked once, at one time, for a block of numbers of quanta and for the places of their hands. The answers exclude each other. Let the rates of the waves fit the marks: in the time `τ` the first hand goes on by `u` marks and the second one by `v` marks. Then the answers `(p + k u, q + k v)` for `k = 0, 1, 2, …` are the moments `k τ` of one story of the rest, the solution of Schrödinger's equation in both classical waves that begins at the answer `(p, q)` (`one_question`). So the answers of one question fall into stories. Within one story both hands go on together, each at its own rate. For two waves of the same frequency and dials with the same number of marks the steps are one mark for each hand, and the difference of the two hands stays the same all along a story (`equal_question`, `same_difference`). The rates must fit the marks. For two frequencies `f` and `g` and the numbers `L` and `M` of marks this can only be if `f L / (g M)` is a fraction of whole numbers. The state fixes the rate of each hand, unless its wave does not act (`one_pace`). -/
namespace Tiedclocks
open ContinuousLinearMap Blocks Blockforce Anyrest Commonhands Clocksagree
open OneTime (turn turn_norm turn_add)
open Wavedial (turn_zero)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- A whole number of full rounds changes nothing. -/
theorem turn_full (z : ℤ) : turn (z * (2 * Real.pi)) = 1 := by
  rw [turn, ← Complex.exp_int_mul_two_pi_mul_I z]
  congr 1
  push_cast
  ring

/-- The place of a hand with `L` marks that was at the mark `p` and has made `k` steps of `u` marks each. The marks are counted round the dial, so this is the rest of `p + k u` after division by `L`. -/
def place (L p : ℕ) (u : ℤ) (k : ℕ) : ℕ := (((p : ℤ) + k * u) % L).toNat

theorem place_lt {L : ℕ} (L0 : 0 < L) (p : ℕ) (u : ℤ) (k : ℕ) : place L p u k < L := by
  have h1 := Int.emod_nonneg ((p : ℤ) + k * u) (by exact_mod_cast L0.ne' : (L : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos ((p : ℤ) + k * u) (by exact_mod_cast L0 : (0 : ℤ) < L)
  unfold place
  omega

/-- No step leaves the hand where it is. -/
theorem place_zero {L p : ℕ} (hp : p < L) (u : ℤ) : place L p u 0 = p := by
  unfold place
  rw [Nat.cast_zero, zero_mul, add_zero, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hp), Int.toNat_natCast]

/-- `k` steps and then `k'` steps are `k + k'` steps. -/
theorem place_add {L : ℕ} (L0 : 0 < L) (p : ℕ) (u : ℤ) (k k' : ℕ) : place L (place L p u k) u k' = place L p u (k + k') := by
  have h1 := Int.emod_nonneg ((p : ℤ) + k * u) (by exact_mod_cast L0.ne' : (L : ℤ) ≠ 0)
  unfold place
  rw [Int.toNat_of_nonneg h1, Int.emod_add_emod]
  congr 2
  push_cast
  ring

/-- With one mark for each step the place is counted as usual. -/
theorem place_one (L p k : ℕ) : place L p 1 k = (p + k) % L := by
  unfold place
  rw [mul_one, show ((p : ℤ) + k) % L = (((p + k) % L : ℕ) : ℤ) by norm_cast, Int.toNat_natCast]

/-- **Equal steps do not change the difference of the two hands**, counted round the dial. -/
theorem same_difference {L : ℕ} (L0 : 0 < L) (p q : ℕ) (u : ℤ) (k : ℕ) : ((place L q u k : ℤ) - place L p u k) % L = ((q : ℤ) - p) % L := by
  have hp : ((place L p u k : ℕ) : ℤ) = ((p : ℤ) + k * u) % L := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast L0.ne'))
  have hq : ((place L q u k : ℕ) : ℤ) = ((q : ℤ) + k * u) % L := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast L0.ne'))
  rw [hp, hq, ← Int.sub_emod]
  congr 1
  ring

/-- The angle of the place after `k` steps is the angle of the start and `k` steps more, up to full rounds. -/
theorem place_angle {L : ℕ} (L0 : 0 < L) (p : ℕ) (u : ℤ) (k : ℕ) : angle L p + k * (u * (2 * Real.pi / L)) = angle L (place L p u k) + ((((p : ℤ) + k * u) / L : ℤ) : ℝ) * (2 * Real.pi) := by
  have h1 := Int.emod_nonneg ((p : ℤ) + k * u) (by exact_mod_cast L0.ne' : (L : ℤ) ≠ 0)
  have h3 : ((place L p u k : ℕ) : ℤ) = ((p : ℤ) + k * u) % L := Int.toNat_of_nonneg h1
  have h2 : ((place L p u k : ℕ) : ℤ) + L * (((p : ℤ) + k * u) / L) = p + k * u := by rw [h3]; exact Int.emod_add_mul_ediv _ _
  have h4 : ((place L p u k : ℕ) : ℝ) + L * ((((p : ℤ) + k * u) / L : ℤ) : ℝ) = p + k * u := by exact_mod_cast h2
  have L0' : (L : ℝ) ≠ 0 := by exact_mod_cast L0.ne'
  have e : (L : ℝ) * (2 * Real.pi / L) = 2 * Real.pi := by field_simp
  rw [angle, angle]
  linear_combination (-(2 * Real.pi / L)) * h4 + ((((p : ℤ) + k * u) / L : ℤ) : ℝ) * e

omit [CompleteSpace W] in
/-- Full rounds of the hands do not change the answer. -/
theorem shown_full (c L e M : ℕ) (φ : ℕ → ℕ → W) (α β : ℝ) (z w : ℤ) : shown c L e M φ (α + z * (2 * Real.pi)) (β + w * (2 * Real.pi)) = shown c L e M φ α β := by
  rw [shown, shown, pair_sum, pair_sum]
  congr 2
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have e : (m : ℝ) * (α + z * (2 * Real.pi)) + n * (β + w * (2 * Real.pi)) = (((m : ℤ) * z + n * w : ℤ) : ℝ) * (2 * Real.pi) + (m * α + n * β) := by
    push_cast
    ring
  rw [e, turn_add, turn_full, mul_one]

omit [CompleteSpace W] in
/-- **Turned marks are the same marks at other places**, if the rates fit the marks. The answer with both hands turned on by the time `k τ` is the answer of the question that is not turned, at the places `p + k u` and `q + k v`. -/
theorem moved {f g τ : ℝ} {L M : ℕ} (L0 : 0 < L) (M0 : 0 < M) {u v : ℤ} (hf : f * τ = u * (2 * Real.pi / L)) (hg : g * τ = v * (2 * Real.pi / M)) (c e : ℕ) (φ : ℕ → ℕ → W) (p q k : ℕ) :
    shown c L e M φ (angle L p + f * (k * τ)) (angle M q + g * (k * τ)) = shown c L e M φ (angle L (place L p u k)) (angle M (place M q v k)) := by
  have ea : angle L p + f * (k * τ) = angle L (place L p u k) + ((((p : ℤ) + k * u) / L : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [← place_angle L0, ← hf]
    ring
  have eb : angle M q + g * (k * τ) = angle M (place M q v k) + ((((q : ℤ) + k * v) / M : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [← place_angle M0, ← hg]
    ring
  rw [ea, eb, shown_full]

/-- The blocks after the first one have the full number of marks. What is not negative adds up to less if the first blocks are left out. -/
theorem full_blocks {F : ℕ → ℕ → ℕ → ℕ → ℝ} (F0 : ∀ i j p q, 0 ≤ F i j p q) (s L s' M I J : ℕ) :
    ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range L, ∑ q ∈ Finset.range M, F (i + 1) (j + 1) p q ≤ ∑ i ∈ Finset.range (I + 1), ∑ j ∈ Finset.range (J + 1), ∑ p ∈ Finset.range (size s L i), ∑ q ∈ Finset.range (size s' M j), F i j p q := by
  rw [Finset.sum_range_succ' _ I]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => F0 _ _ _ _))
  rw [Finset.sum_range_succ' _ J]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => F0 _ _ _ _)

/-- **One question, many stories.** The rest is anything, with any law `R`, and the two waves act on it by any bounded quantities `A` and `B`. Take *any* state with one exact energy and finite means of the numbers of quanta. Ask both waves once, at one time, for a block of numbers of quanta and for the places of the two hands on dials with `L` and `M` marks. These answers exclude each other. Let the rates fit the marks: in the time `τ` the first hand goes on by `u` marks and the second one by `v` marks, for whole numbers `u` and `v`. Then for each pair of full blocks and each pair of places `p`, `q` there is one solution `ψ i j p q` of Schrödinger's equation for the rest in both classical waves, and the answers `(p + k u, q + k v)` of the same question leave the rest in the states `ψ i j p q (k τ)`, for `k = 0, 1, 2, …`, up to the turning of the phase. The squares of all errors add up to at most `(k τ) ^ 2` times the number of `common_time`. The chances of the answers `(p + k u, q + k v)` and `(p, q)` differ by at most twice `k τ` times the root of that number, all differences added up.

So **the answers of one question, which exclude each other, fall into stories**. Within one story both hands go on together, each at its own rate, and the rest follows Schrödinger's equation from one answer to the next. A story is named by what the steps do not change. For equal steps and equal numbers of marks (`u = v`, `L = M`) the difference `q - p` of the two hands, counted round the dial, stays the same all along a story (`same_difference`), and for steps of one mark it names the story.

The first blocks, with fewer numbers of quanta than marks, are left out. The blocks and the solutions do not depend on `τ`, `u` and `v`. After as many steps as bring both hands back to their places the story has come back to the answer where it began, so one story has no more different moments than that. -/
theorem one_question {f g E TA TB : ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes R) {A B : W →L[ℂ] W} {φ : ℕ → ℕ → W} (st : Both f g R A B E φ) (meanA : HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) * ‖φ p.1 p.2‖ ^ 2) TA) (meanB : HasSum (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) * ‖φ p.1 p.2‖ ^ 2) TB) {L M : ℕ} (L0 : 0 < L) (M0 : 0 < M) :
    ∃ s s', 0 < s ∧ s ≤ L ∧ 0 < s' ∧ s' ≤ M ∧ ∃ ψ : ℕ → ℕ → ℕ → ℕ → ℝ → W,
      (∀ i j p q, Story f g R A B E φ (start s L (i + 1)) L (start s' M (j + 1)) M (angle L p) (angle M q) (ψ i j p q)) ∧
      ∀ (τ : ℝ) (u v : ℤ), 0 ≤ τ → f * τ = u * (2 * Real.pi / L) → g * τ = v * (2 * Real.pi / M) → ∀ I J k : ℕ,
        ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range L, ∑ q ∈ Finset.range M,
          ‖turn (-E * (k * τ)) • shown (start s L (i + 1)) L (start s' M (j + 1)) M φ (angle L (place L p u k)) (angle M (place M q v k)) - ψ i j p q (k * τ)‖ ^ 2 ≤ (k * τ) ^ 2 * (16 * (‖A‖ ^ 2 * (L + 2 * TA / L) + ‖B‖ ^ 2 * (M + 2 * TB / M))) ∧
        ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range L, ∑ q ∈ Finset.range M,
          |‖shown (start s L (i + 1)) L (start s' M (j + 1)) M φ (angle L (place L p u k)) (angle M (place M q v k))‖ ^ 2 - ‖shown (start s L (i + 1)) L (start s' M (j + 1)) M φ (angle L p) (angle M q)‖ ^ 2| ≤ 2 * (k * τ * √(16 * (‖A‖ ^ 2 * (L + 2 * TA / L) + ‖B‖ ^ 2 * (M + 2 * TB / M)))) := by
  obtain ⟨s, s', s0, sL, s0', sM, ψ, story, near⟩ := common_time law st meanA meanB L0 M0
  have TA0 : 0 ≤ TA := meanA.nonneg fun p => by positivity
  have TB0 : 0 ≤ TB := meanB.nonneg fun p => by positivity
  refine ⟨s, s', s0, sL, s0', sM, fun i j => ψ (i + 1) (j + 1), fun i j p q => story (i + 1) (j + 1) p q, fun τ u v τ0 hf hg I J k => ?_⟩
  have t0 : (0 : ℝ) ≤ k * τ := by positivity
  set C : ℝ := 16 * (‖A‖ ^ 2 * (L + 2 * TA / L) + ‖B‖ ^ 2 * (M + 2 * TB / M)) with hC
  have C0 : 0 ≤ C := by positivity
  have all := near (I + 1) (J + 1) (k * τ) t0
  have sq : (k * τ) ^ 2 * C = (k * τ * √C) ^ 2 := by rw [mul_pow _ (√C), Real.sq_sqrt C0]
  have ch := agree (f := f) (g := g) st.one s L s' M (I + 1) (J + 1) (fun i j p q => (story i j p q).begins) (fun i j p q => (story i j p q).keeps) (by positivity : (0 : ℝ) ≤ k * τ * √C) (sq ▸ all)
  constructor
  · refine le_trans (le_trans (le_of_eq ?_) (full_blocks (F := fun i j p q => ‖turn (-E * (k * τ)) • shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * (k * τ)) (angle (size s' M j) q + g * (k * τ)) - ψ i j p q (k * τ)‖ ^ 2) (fun i j p q => sq_nonneg _) s L s' M I J)) all
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    show _ = ‖turn (-E * (k * τ)) • shown (start s L (i + 1)) L (start s' M (j + 1)) M φ (angle L p + f * (k * τ)) (angle M q + g * (k * τ)) - ψ (i + 1) (j + 1) p q (k * τ)‖ ^ 2
    rw [moved L0 M0 hf hg]
  · refine le_trans (le_trans (le_of_eq ?_) (full_blocks (F := fun i j p q => |‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p + f * (k * τ)) (angle (size s' M j) q + g * (k * τ))‖ ^ 2 - ‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) φ (angle (size s L i) p) (angle (size s' M j) q)‖ ^ 2|) (fun i j p q => abs_nonneg _) s L s' M I J)) ch
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    show _ = |‖shown (start s L (i + 1)) L (start s' M (j + 1)) M φ (angle L p + f * (k * τ)) (angle M q + g * (k * τ))‖ ^ 2 - ‖shown (start s L (i + 1)) L (start s' M (j + 1)) M φ (angle L p) (angle M q)‖ ^ 2|
    rw [moved L0 M0 hf hg]

/-- **Two waves of the same frequency, asked once.** Both dials have `L` marks. Then one step is one mark for each hand, and it takes the `L`-th part of a round, the time `2 π / (f L)`. The answers `(p + k, q + k)` of the one question, counted round the dial, leave the rest in the states of one story at the times `k` steps after the answer `(p, q)`. The difference of the two hands names the story. -/
theorem equal_question {f E TA TB : ℝ} (f0 : 0 < f) {R : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes R) {A B : W →L[ℂ] W} {φ : ℕ → ℕ → W} (st : Both f f R A B E φ) (meanA : HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) * ‖φ p.1 p.2‖ ^ 2) TA) (meanB : HasSum (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) * ‖φ p.1 p.2‖ ^ 2) TB) {L : ℕ} (L0 : 0 < L) :
    ∃ s s', 0 < s ∧ s ≤ L ∧ 0 < s' ∧ s' ≤ L ∧ ∃ ψ : ℕ → ℕ → ℕ → ℕ → ℝ → W,
      (∀ i j p q, Story f f R A B E φ (start s L (i + 1)) L (start s' L (j + 1)) L (angle L p) (angle L q) (ψ i j p q)) ∧
      ∀ I J k : ℕ,
        ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range L, ∑ q ∈ Finset.range L,
          ‖turn (-E * (k * (2 * Real.pi / (f * L)))) • shown (start s L (i + 1)) L (start s' L (j + 1)) L φ (angle L ((p + k) % L)) (angle L ((q + k) % L)) - ψ i j p q (k * (2 * Real.pi / (f * L)))‖ ^ 2 ≤ (k * (2 * Real.pi / (f * L))) ^ 2 * (16 * (‖A‖ ^ 2 * (L + 2 * TA / L) + ‖B‖ ^ 2 * (L + 2 * TB / L))) := by
  obtain ⟨s, s', s0, sL, s0', sM, ψ, story, near⟩ := one_question law st meanA meanB L0 L0
  refine ⟨s, s', s0, sL, s0', sM, ψ, story, fun I J k => ?_⟩
  have L0' : (L : ℝ) ≠ 0 := by exact_mod_cast L0.ne'
  have hf : f * (2 * Real.pi / (f * L)) = ((1 : ℤ) : ℝ) * (2 * Real.pi / L) := by
    push_cast
    field_simp
  have k1 := (near (2 * Real.pi / (f * L)) 1 1 (by positivity) hf hf I J k).1
  simp only [place_one] at k1
  exact k1

/-- **A state fits one rate of each hand only**, unless the numbers of quanta of this wave are sharp. Let one state fulfil the equation without time with two frequencies `g` and `g'` of the second wave, and with the energies `E` and `E'`. Then the rest has a state `φ m n` other than zero only for the numbers `n` of quanta with `(g' - g) n = E' - E`. For `g' ≠ g` this is at most one number. -/
theorem sharp_number {f g g' E E' : ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A B : W →L[ℂ] W} {φ : ℕ → ℕ → W} (st : Both f g R A B E φ) (st' : Both f g' R A B E' φ) (m n : ℕ) : φ m n = 0 ∨ (g' - g) * n = E' - E := by
  have h := st.rule m n 0
  have h' := st'.rule m n 0
  have k : HasDerivAt (fun s : ℝ => turn (((g' - g) * n - (E' - E)) * s) • turn ((f * m + g * n - E) * s) • (R s).symm (φ m n)) _ 0 := (Anyroom.turn_moves ((g' - g) * n - (E' - E)) 0).smul h
  have e : (fun s : ℝ => turn (((g' - g) * n - (E' - E)) * s) • turn ((f * m + g * n - E) * s) • (R s).symm (φ m n)) = fun s => turn ((f * m + g' * n - E') * s) • (R s).symm (φ m n) := by
    funext s
    rw [smul_smul, ← turn_add]
    congr 2
    ring
  rw [e] at k
  have u := h'.unique k
  simp only [mul_zero, turn_zero, one_smul, mul_one] at u
  rw [left_eq_add, smul_eq_zero] at u
  rcases u with u | u
  · right
    have z : (((g' - g) * n - (E' - E) : ℝ) : ℂ) = 0 := (mul_eq_zero.mp u).resolve_left Complex.I_ne_zero
    have := Complex.ofReal_eq_zero.mp z
    linarith
  · left
    exact (R 0).symm.map_eq_zero_iff.mp u

/-- **The state fixes the rate of each hand, unless its wave does not act.** Let one state fulfil the equation without time with two different frequencies `g ≠ g'` of the second wave. Then the quantity `B` by which this wave acts gives zero on every state of the rest that occurs. So `one_question` holds with one rate of the second hand only, as long as the second wave does anything to the rest: the steps `(u, v)` that lead from one moment of a story to the next are not ours to choose. -/
theorem one_pace {f g g' E E' : ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A B : W →L[ℂ] W} {φ : ℕ → ℕ → W} (st : Both f g R A B E φ) (st' : Both f g' R A B E' φ) (ne : g ≠ g') (m n : ℕ) : B (φ m n) = 0 := by
  rcases sharp_number st st' m n with h | h
  · rw [h, map_zero]
  · have none : ∀ m' k : ℕ, 0 < k → φ m' (n + k) = 0 := fun m' k k0 => by
      rcases sharp_number st st' m' (n + k) with h' | h'
      · exact h'
      · exfalso
        push_cast at h'
        have : (g' - g) * (k : ℝ) = 0 := by linarith
        rcases mul_eq_zero.mp this with a | a
        · exact ne (by linarith)
        · exact k0.ne' (by exact_mod_cast a)
    have z1 : φ (m - 1) (n + 1) = 0 := none _ 1 one_pos
    have z2 : φ (m + 1) (n + 1) = 0 := none _ 1 one_pos
    have z3 : φ m (n + 1 + 1) = 0 := none m 2 (by norm_num)
    have z : φ m (n + 1) = 0 := none m 1 one_pos
    have r := st.rule m (n + 1) 0
    rw [z] at r
    simp only [map_zero, smul_zero] at r
    have u := r.unique (hasDerivAt_const (0 : ℝ) (0 : W))
    have v : acts A (fun m => φ m (n + 1)) m + acts B (φ m) (n + 1) = 0 := (R 0).symm.map_eq_zero_iff.mp (((smul_eq_zero.mp u).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero) |> smul_eq_zero.mp).resolve_left (by rw [mul_zero, turn_zero]; exact one_ne_zero))
    simp only [acts] at v
    rw [z1, z2, z3, Nat.add_sub_cancel] at v
    simp only [map_zero, smul_zero, zero_add, add_zero] at v
    exact (smul_eq_zero.mp v).resolve_left (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))

#print axioms turn_full
#print axioms place_lt
#print axioms place_zero
#print axioms place_add
#print axioms place_one
#print axioms same_difference
#print axioms place_angle
#print axioms shown_full
#print axioms moved
#print axioms full_blocks
#print axioms one_question
#print axioms equal_question
#print axioms sharp_number
#print axioms one_pace
end Tiedclocks
