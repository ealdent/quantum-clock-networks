import Anyrest

/- **The rest of the world changes in the time that the wave shows.** Take the states with one exact energy of `Anyrest`. Let the energy between the wave and the rest have the mean value `J` in this state (`between`). If every answer of the rest to the quantity `A` were the same at all marks of a block, the force of the classical wave would add up to zero over a round, and `J` would be zero. So the answers change, and the changes, each times the strength of the wave, add up to at least `|J|`, up to a small error (`rest_moves`). Nothing else is needed of the rest: it can have infinitely many levels and any energy. `clock_and_change` puts this together with `Anyrest.every_rest`, for one and the same way to cut the numbers of quanta into blocks. -/
namespace Restmoves
open ContinuousLinearMap Blocks Blockforce Anyrest
open OneTime (turn turn_norm turn_add)
open Wavecourse (force)
open Wavedial (turn_conj)
open scoped ComplexConjugate InnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The energy between the wave and the rest**, for `n` quanta. All of them together add up to its mean value in the state. -/
noncomputable def between (A : W →L[ℂ] W) (φ : ℕ → W) (n : ℕ) : ℂ := ⟪φ n, acts A φ n⟫_ℂ

/-- **The answer of the rest to the quantity `A`** at the mark `b` of the block `c`. It contains the chance of the mark. -/
noncomputable def answer (c L : ℕ) (A : W →L[ℂ] W) (φ : ℕ → W) (b : ℕ) : ℂ := ⟪left c L φ b, A (left c L φ b)⟫_ℂ

omit [CompleteSpace W] in
/-- If the last number of a block and one more is counted with the first one, the marks see all parts. -/
theorem wrapped (c : ℕ) {L : ℕ} (L0 : 0 < L) (v : ℕ → W) : ∑ b ∈ Finset.range L, ‖(((√(L : ℝ))⁻¹ : ℝ) : ℂ) • ∑ n ∈ Finset.Ico c (c + L + 1), turn (n * angle L b) • v n‖ ^ 2 ≤ 2 * ∑ n ∈ Finset.Ico c (c + L + 1), ‖v n‖ ^ 2 := by
  set w : ℕ → W := fun n => v n + if n = c then v (c + L) else 0 with hw
  have cm : c ∈ block c L := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have e : ∀ b, (((√(L : ℝ))⁻¹ : ℝ) : ℂ) • ∑ n ∈ Finset.Ico c (c + L + 1), turn (n * angle L b) • v n = left c L w b := fun b => by
    rw [left_view, view, Finset.sum_Ico_succ_top (by omega)]
    congr 1
    have k : ∀ n : ℕ, turn (n * angle L b) • w n = turn (n * angle L b) • v n + if n = c then turn (n * angle L b) • v (c + L) else 0 := fun n => by
      rw [hw]
      dsimp only
      split_ifs <;> simp
    simp only [k]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ c, if_pos cm]
    congr 2
    rw [show ((c + L : ℕ) : ℝ) * angle L b = L * angle L b + c * angle L b by push_cast; ring, turn_add, turn_back (by omega), mul_one]
  simp only [e]
  rw [whole]
  have s : ∀ n, ‖w n‖ ^ 2 ≤ 2 * ‖v n‖ ^ 2 + if n = c then 2 * ‖v (c + L)‖ ^ 2 else 0 := fun n => by
    rw [hw]
    dsimp only
    split_ifs
    · have a := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v n) (v (c + L))) 2
      nlinarith [sq_nonneg (‖v n‖ - ‖v (c + L)‖)]
    · rw [add_zero, add_zero]
      nlinarith [sq_nonneg ‖v n‖]
  refine (Finset.sum_le_sum fun n _ => s n).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ c, if_pos cm, ← Finset.mul_sum, Finset.sum_Ico_succ_top (by omega), block]
  ring

/-- What the interaction does at the mark `b` beyond the force of the classical wave. -/
noncomputable def beyond (c L : ℕ) (A : W →L[ℂ] W) (φ : ℕ → W) (b : ℕ) : W := left c L (acts A φ) b - force c A (angle L b) (left c L φ b)

/-- **The rests at all marks of a block together are small.** -/
theorem beyond_small {c L : ℕ} (L0 : 0 < L) (A : W →L[ℂ] W) (φ : ℕ → W) : ∑ b ∈ Finset.range L, ‖beyond c L A φ b‖ ^ 2 ≤ 4 * (‖A‖ ^ 2 * (2 * L * ∑ n ∈ block c L, ‖φ n‖ ^ 2 + loss φ c + loss φ (c + L))) := by
  set u : ℂ := (((√(L : ℝ))⁻¹ : ℝ) : ℂ) with hu
  set X : ℕ → W := fun b => u • ∑ n ∈ Finset.Ico c (c + L + 1), turn (n * angle L b) • up c L A φ n with hX
  set Y : ℕ → W := fun b => u • ∑ n ∈ Finset.Ico c (c + L + 1), turn (n * angle L b) • down c L A φ n with hY
  have e : ∀ b, beyond c L A φ b = X b + turn (-angle L b) • Y b := fun b => by
    have k : beyond c L A φ b = u • rest c L A φ (angle L b) := by rw [beyond, rest, left_view, left_view, map_smul, smul_sub]
    rw [k, rest_eq, smul_add, smul_comm u (turn _)]
  have k : ∀ b, ‖beyond c L A φ b‖ ^ 2 ≤ 2 * ‖X b‖ ^ 2 + 2 * ‖Y b‖ ^ 2 := fun b => by
    have a : ‖beyond c L A φ b‖ ≤ ‖X b‖ + ‖Y b‖ := by
      rw [e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul (turn _) (Y b), turn_norm, one_mul]
    have b' := pow_le_pow_left₀ (norm_nonneg _) a 2
    nlinarith [sq_nonneg (‖X b‖ - ‖Y b‖)]
  refine (Finset.sum_le_sum fun b _ => k b).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have a := wrapped c L0 (up c L A φ)
  have b := wrapped c L0 (down c L A φ)
  have p := parts_small L0 A φ (c := c)
  rw [← hu] at a b
  linarith

/-- The angles of all marks add up to zero, if there are at least two. -/
theorem marks_round {L : ℕ} (L2 : 2 ≤ L) : ∑ b ∈ Finset.range L, turn (angle L b) = 0 := by
  have k := all_marks (L := L) (c := 0) (n := 1) (m := 0) (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  simpa using k

/-- The mean force of the classical wave in one state. -/
theorem force_mean (c : ℝ) (A : W →L[ℂ] W) (θ : ℝ) (x : W) : ⟪x, force c A θ x⟫_ℂ = (√c : ℂ) * (turn θ * ⟪x, A x⟫_ℂ + conj (turn θ * ⟪x, A x⟫_ℂ)) := by
  show ⟪x, (√c : ℂ) • (turn θ • A x + turn (-θ) • adjoint A x)⟫_ℂ = _
  rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, adjoint_inner_right, map_mul, turn_conj, inner_conj_symm]

/-- **One block**: the energy between the wave and the rest is at most the changes of the answers, each times the strength of the wave, and the small rests. -/
theorem one_block_moves {c L : ℕ} (ok : 2 ≤ L ∨ c = 0) (A : W →L[ℂ] W) (φ : ℕ → W) :
    ‖∑ n ∈ block c L, between A φ n‖ ≤ 2 * √(c : ℝ) * ∑ b ∈ Finset.range L, ‖answer c L A φ b - answer c L A φ 0‖ + ∑ b ∈ Finset.range L, ‖left c L φ b‖ * ‖beyond c L A φ b‖ := by
  set a : ℕ → ℂ := answer c L A φ with ha
  have e : ∑ n ∈ block c L, between A φ n = ∑ b ∈ Finset.range L, (√(c : ℝ) : ℂ) * (turn (angle L b) * (a b - a 0) + conj (turn (angle L b) * (a b - a 0))) + ∑ b ∈ Finset.range L, ⟪left c L φ b, beyond c L A φ b⟫_ℂ := by
    have zero : ∑ b ∈ Finset.range L, (√(c : ℝ) : ℂ) * (turn (angle L b) * a 0 + conj (turn (angle L b) * a 0)) = 0 := by
      rcases ok with L2 | rfl
      · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← map_sum, ← Finset.sum_mul, marks_round L2]
        simp
      · simp
    have p : ∀ b, ⟪left c L φ b, left c L (acts A φ) b⟫_ℂ = (√(c : ℝ) : ℂ) * (turn (angle L b) * (a b - a 0) + conj (turn (angle L b) * (a b - a 0))) + (√(c : ℝ) : ℂ) * (turn (angle L b) * a 0 + conj (turn (angle L b) * a 0)) + ⟪left c L φ b, beyond c L A φ b⟫_ℂ := fun b => by
      rw [beyond, inner_sub_right, force_mean, ha, answer]
      simp only [map_mul, map_sub]
      ring
    simp only [between]
    rw [← together, Finset.sum_congr rfl fun b _ => p b, Finset.sum_add_distrib, Finset.sum_add_distrib, zero, add_zero]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_inner_le_norm _ _)))
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have k : ‖turn (angle L b) * (a b - a 0) + conj (turn (angle L b) * (a b - a 0))‖ ≤ 2 * ‖a b - a 0‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [RCLike.norm_conj, norm_mul, turn_norm, one_mul, two_mul]
  have := mul_le_mul_of_nonneg_left k (Real.sqrt_nonneg (c : ℝ))
  linarith

/-- **All changes together**, in the first `I` blocks: the sum over the blocks and marks of the change of the answer since the first mark, each times twice the root of the number of quanta. -/
noncomputable def changes (s L : ℕ) (A : W →L[ℂ] W) (φ : ℕ → W) (I : ℕ) : ℝ :=
  ∑ i ∈ Finset.range I, 2 * √(start s L i : ℝ) * ∑ b ∈ Finset.range (size s L i), ‖answer (start s L i) (size s L i) A φ b - answer (start s L i) (size s L i) A φ 0‖

/-- **The rest must move**, if the cuts are made where little is lost. -/
theorem rest_moves (A : W →L[ℂ] W) {φ : ℕ → W} (one : HasSum (fun n => ‖φ n‖ ^ 2) 1) {s L : ℕ} (s0 : 0 < s) (sL : s ≤ L) (L2 : 2 ≤ L) {X : ℝ} (cut : ∀ I, ∑ i ∈ Finset.range I, loss φ (start s L (i + 1)) ≤ X) (I : ℕ) :
    ‖∑ n ∈ Finset.range (start s L I), between A φ n‖ ≤ changes s L A φ I + √(8 * ‖A‖ ^ 2 * (L + X)) := by
  have sz : ∀ i, 0 < size s L i := fun i => by cases i <;> simp only [size] <;> omega
  have cover : ∀ g : ℕ → ℂ, ∑ n ∈ Finset.range (start s L I), g n = ∑ i ∈ Finset.range I, ∑ n ∈ block (start s L i) (size s L i), g n := fun g => by
    induction I with
    | zero => simp [start]
    | succ I ih => rw [Finset.sum_range_succ, ← ih, next, block, Finset.sum_range_add_sum_Ico _ (Nat.le_add_right _ _)]
  rw [cover]
  have each : ∀ i ∈ Finset.range I, _ := fun i _ => one_block_moves (c := start s L i) (L := size s L i) (by cases i with | zero => exact Or.inr rfl | succ i => exact Or.inl L2) A φ
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum each).trans ?_)
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  rw [Finset.sum_sigma']
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have a : ∑ p ∈ (Finset.range I).sigma fun i => Finset.range (size s L i), ‖left (start s L p.1) (size s L p.1) φ p.2‖ ^ 2 ≤ 1 := by
    rw [Finset.sum_sigma]
    simp only [whole]
    rw [blocks_sum]
    exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) one
  have b : ∑ p ∈ (Finset.range I).sigma fun i => Finset.range (size s L i), ‖beyond (start s L p.1) (size s L p.1) A φ p.2‖ ^ 2 ≤ 8 * ‖A‖ ^ 2 * (L + X) := by
    rw [Finset.sum_sigma]
    refine (Finset.sum_le_sum fun i _ => beyond_small (sz i) A φ).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have k := blocks_small one sL cut I
    have := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 4 * ‖A‖ ^ 2)
    linarith
  calc √(∑ p ∈ (Finset.range I).sigma fun i => Finset.range (size s L i), ‖left (start s L p.1) (size s L p.1) φ p.2‖ ^ 2) * √(∑ p ∈ (Finset.range I).sigma fun i => Finset.range (size s L i), ‖beyond (start s L p.1) (size s L p.1) A φ p.2‖ ^ 2) ≤ 1 * √(8 * ‖A‖ ^ 2 * (L + X)) :=
        mul_le_mul (Real.sqrt_le_one.mpr a) (Real.sqrt_le_sqrt b) (Real.sqrt_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The energy between the wave and the rest has a mean value, if the mean number of quanta is finite. -/
theorem between_adds (A : W →L[ℂ] W) {φ : ℕ → W} (one : Summable fun n => ‖φ n‖ ^ 2) (mean : Summable fun n : ℕ => ((n : ℝ) + 1) * ‖φ n‖ ^ 2) : Summable (between A φ) := by
  have more : Summable fun n : ℕ => ‖φ (n + 1)‖ ^ 2 := (summable_nat_add_iff 1).mpr one
  have less : Summable fun n : ℕ => ‖φ (n - 1)‖ ^ 2 := (summable_nat_add_iff 1).mp (by simpa only [add_tsub_cancel_right] using one)
  refine Summable.of_norm_bounded (g := fun n : ℕ => ‖A‖ * ((((n : ℝ) + 1) * ‖φ n‖ ^ 2 + ‖φ (n - 1)‖ ^ 2) + (((n : ℝ) + 1) * ‖φ n‖ ^ 2 + ‖φ (n + 1)‖ ^ 2))) (((mean.add less).add (mean.add more)).mul_left _) fun n => ?_
  have a : ∀ (B : W →L[ℂ] W) (x : ℝ) (v : W), ‖B‖ ≤ ‖A‖ → 0 ≤ x → x ≤ n + 1 → ‖φ n‖ * ‖(√x : ℂ) • B v‖ ≤ ‖A‖ * (((n : ℝ) + 1) * ‖φ n‖ ^ 2 + ‖v‖ ^ 2) := fun B x v hB x0 xn => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have k := (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    have r := Real.sq_sqrt x0
    have q : √x * ‖φ n‖ * ‖v‖ ≤ ((n : ℝ) + 1) * ‖φ n‖ ^ 2 + ‖v‖ ^ 2 := by
      have t := mul_le_mul_of_nonneg_right xn (sq_nonneg ‖φ n‖)
      have u : (√x * ‖φ n‖) ^ 2 = x * ‖φ n‖ ^ 2 := by rw [mul_pow, r]
      nlinarith [sq_nonneg (√x * ‖φ n‖ - ‖v‖), sq_nonneg (√x * ‖φ n‖), sq_nonneg ‖v‖]
    calc ‖φ n‖ * (√x * ‖B v‖) ≤ ‖φ n‖ * (√x * (‖A‖ * ‖v‖)) := by gcongr
      _ = ‖A‖ * (√x * ‖φ n‖ * ‖v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left q (norm_nonneg _)
  rw [between, acts, inner_add_right]
  refine (norm_add_le _ _).trans ?_
  show _ ≤ ‖A‖ * _
  rw [mul_add]
  refine add_le_add ((norm_inner_le_norm _ _).trans (a A n _ le_rfl (Nat.cast_nonneg n) (by linarith))) ((norm_inner_le_norm _ _).trans ?_)
  have k := a (adjoint A) ((n : ℝ) + 1) (φ (n + 1)) (LinearIsometryEquiv.norm_map _ _).le (by positivity) le_rfl
  exact_mod_cast k

/-- **A time for the rest of the world, and a change in it.** The rest may be anything, with any law `R`. One wave acts on it by `l d`, where `l` is the strength of a single quantum. The whole state has one exact energy. The strength of the wave has the bound `G`, and `J` is the mean energy between the wave and the rest. Then there are a number `L ≥ G / l` of marks and cuts between the numbers of quanta for which both is true.
* `ψ i` is a solution of Schrödinger's equation for the rest in the classical wave of the block `i`. At the mark `b` the rest is in the state `ψ i` at the time of this mark, up to the turning of its phase. The mean square of all errors is at most `16 (2 π / f) ^ 2 ‖d‖ ^ 2 (G + l) l`.
* The changes of the rest, as `changes` measures them, are at least `|J|`, up to the error `√(32 ‖d‖ ^ 2 (G + l) l)` and up to any `ε`, if enough blocks are counted.
Both errors go to zero if `l` goes to zero with the same `G`. -/
theorem clock_and_change {f E T l G : ℝ} (f0 : 0 < f) (l0 : 0 < l) (G0 : 0 < G) {R : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes R) (d : W →L[ℂ] W) {φ : ℕ → W} (st : Rests f R ((l : ℂ) • d) E φ) (mean : HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖φ n‖ ^ 2) T) (strong : l ^ 2 * T ≤ G ^ 2) :
    ∃ L s : ℕ, 2 ≤ L ∧ G / l ≤ L ∧ 0 < s ∧ s ≤ L ∧
      (∃ ψ : ℕ → ℝ → W, (∀ i, ψ i 0 = left (start s L i) (size s L i) φ 0 ∧ (∀ t, ‖ψ i t‖ = ‖ψ i 0‖) ∧ Runs f R ((l : ℂ) • d) (start s L i) (ψ i)) ∧
        ∀ I, ∑ i ∈ Finset.range I, ∑ b ∈ Finset.range (size s L i), ‖turn (-E * moment f (size s L i) b) • left (start s L i) (size s L i) φ b - ψ i (moment f (size s L i) b)‖ ^ 2 ≤ 16 * (2 * Real.pi / f) ^ 2 * ‖d‖ ^ 2 * ((G + l) * l)) ∧
      ∀ ε, 0 < ε → ∃ I₀, ∀ I, I₀ ≤ I → ‖∑' n, between ((l : ℂ) • d) φ n‖ ≤ changes s L ((l : ℂ) • d) φ I + √(32 * ‖d‖ ^ 2 * ((G + l) * l)) + ε := by
  obtain ⟨L, L2, many, small⟩ := small_error l0 G0 strong d
  have L0 : 0 < L := by omega
  obtain ⟨s, s0, sL, cut⟩ := good_cut mean L0
  obtain ⟨ψ, sol, near⟩ := all_blocks f0 law st s0 sL cut
  refine ⟨L, s, L2, many, s0, sL, ⟨ψ, sol, fun I => (near I).trans ?_⟩, fun ε ε0 => ?_⟩
  · have := mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 4 * (2 * Real.pi / f) ^ 2)
    linarith
  have sums := (between_adds ((l : ℂ) • d) st.one.summable mean.summable).hasSum.tendsto_sum_nat.norm
  have grow : Filter.Tendsto (start s L) Filter.atTop Filter.atTop := Filter.tendsto_atTop_mono (fun i => by
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      show i + 1 ≤ s + L * i
      have := Nat.le_mul_of_pos_left i L0
      omega) Filter.tendsto_id
  obtain ⟨I₀, h⟩ := Filter.eventually_atTop.mp ((sums.comp grow).eventually (lt_mem_nhds (sub_lt_self _ ε0)))
  refine ⟨I₀, fun I hI => ?_⟩
  have a := h I hI
  have b := rest_moves ((l : ℂ) • d) st.one s0 sL L2 cut I
  have c : √(8 * ‖(l : ℂ) • d‖ ^ 2 * (L + 2 * T / L)) ≤ √(32 * ‖d‖ ^ 2 * ((G + l) * l)) := Real.sqrt_le_sqrt (by linarith)
  simp only [Function.comp_apply] at a
  linarith

#print axioms wrapped
#print axioms beyond_small
#print axioms marks_round
#print axioms force_mean
#print axioms one_block_moves
#print axioms rest_moves
#print axioms between_adds
#print axioms clock_and_change
end Restmoves
