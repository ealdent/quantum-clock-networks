import Blockforce
import Coursetime

/- **Every strong wave of light is a clock for the rest of the world.** One wave has the frequency `f`. The rest of the world may be anything that has states and a law: bodies with any number of levels, all other waves, the size of space. It is described by a Hilbert space `W` and by its law `R` without the wave. The energy behind `R` may be bounded or not. It is assumed that a state of length one with one exact energy exists. For a rest whose energies lie dense this may fail. The wave acts on the rest by one bounded quantity `A`. The whole state has one exact energy, so it never changes (`Rests`).

**Then the wave shows the rest a time** (`every_rest`). The numbers of quanta are cut into blocks, at places that are chosen for the state. Ask the wave for a block and for a mark of its phase. These answers exclude each other. For each block there is one solution of Schrödinger's equation in a classical wave, and the states in which the marks leave the rest are the moments of this solution. This holds for *every* such state with a finite mean number of quanta. The squares of all errors add up to at most `4 (2 π / f) ^ 2 ‖A‖ ^ 2 (L + 2 T / L)`, where `L` is the number of marks and `T` the mean number of quanta and one more. `small_error` chooses `L`: if single quanta act with the strength `l` and `l ^ 2 T ≤ G ^ 2`, the bound is at most a number times `(G + l) l`. It goes to zero if single quanta get weaker and the strength of the wave stays the same. The marks tell a time within one round of the wave, and each solution repeats after a round, up to its phase and the error (`Clocksagree.comes_back`). The theorem is also true for a wave that does not act at all. Whether the rest changes is the subject of `Restmoves`. -/
namespace Anyrest
open ContinuousLinearMap MeasureTheory Blocks Blockforce
open OneTime (turn turn_norm turn_add)
open Wavecourse (force)
open Wavedial (turn_zero)
open Inlight (Evolves)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace W] in
/-- **A law that does not depend on the time.** Every energy gives such a law, whether it has a bound or not. -/
structure Goes (R : ℝ → W ≃ₗᵢ[ℂ] W) : Prop where
  start : ∀ v, R 0 v = v
  group : ∀ s t v, R (s + t) v = R s (R t v)
  cont : ∀ v, Continuous fun t => R t v

/-- **The equation without time for one wave and the rest of the world.** `φ n` is the state of the rest that belongs to `n` quanta of the wave. For every `n` the energy of the wave, the energy of the rest and the energy between the two add up to `E`. The energy `h` of the rest appears through its law `R t = exp (- i h t)`: the condition says that `φ n` is in the domain of `h` and that `f n φ n + h φ n + acts A φ n = E φ n`. -/
structure Rests (f : ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (A : W →L[ℂ] W) (E : ℝ) (φ : ℕ → W) : Prop where
  one : HasSum (fun n => ‖φ n‖ ^ 2) 1
  rule : ∀ (n : ℕ) (s : ℝ), HasDerivAt (fun s => turn ((f * n - E) * s) • (R s).symm (φ n)) (-Complex.I • turn ((f * n - E) * s) • (R s).symm (acts A φ n)) s

/-- **Schrödinger's equation** for the rest of the world in a classical wave with the strength of `c` quanta and the frequency `f`. The energy of the rest appears through its law `R`. -/
def Runs (f : ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (A : W →L[ℂ] W) (c : ℕ) (ψ : ℝ → W) : Prop :=
  ∀ t, HasDerivAt (fun t => (R t).symm (ψ t)) (-Complex.I • (R t).symm (force c A (f * t) (ψ t))) t

theorem force_self (c : ℝ) (A : W →L[ℂ] W) (θ : ℝ) : adjoint (force c A θ) = force c A θ := by
  have k : ∀ x : ℝ, (starRingEnd ℂ) (turn x) = turn (-x) := Wavedial.turn_conj
  rw [force, LinearIsometryEquiv.map_smulₛₗ, map_add, LinearIsometryEquiv.map_smulₛₗ, LinearIsometryEquiv.map_smulₛₗ, adjoint_adjoint, k, k, neg_neg, Complex.conj_ofReal, add_comm]

/-- **Schrödinger's equation on the dial**, with the rest of the interaction. This is exact. -/
theorem view_moves {f E : ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : W →L[ℂ] W} {φ : ℕ → W} (st : Rests f R A E φ) (c L : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (R s).symm (turn (-E * s) • view c L φ (f * s))) (-Complex.I • (R t).symm (force c A (f * t) (turn (-E * t) • view c L φ (f * t)) + turn (-E * t) • rest c L A φ (f * t))) t := by
  have e : ∀ (χ : ℕ → W) (s : ℝ), (R s).symm (turn (-E * s) • view c L χ (f * s)) = ∑ n ∈ block c L, turn ((f * n - E) * s) • (R s).symm (χ n) := fun χ s => by
    rw [map_smul, view, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, smul_smul, ← turn_add]
    congr 2
    ring
  have g : force c A (f * t) (turn (-E * t) • view c L φ (f * t)) + turn (-E * t) • rest c L A φ (f * t) = turn (-E * t) • view c L (acts A φ) (f * t) := by
    rw [rest, map_smul, smul_sub, add_sub_cancel]
  rw [g, e (acts A φ) t, Finset.smul_sum]
  simp only [e φ]
  exact HasDerivAt.fun_sum fun n _ => st.rule n t

/-- **One history** on one block. -/
theorem one_history {f E : ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes R) {A : W →L[ℂ] W} {φ : ℕ → W} (st : Rests f R A E φ) (c L : ℕ) :
    ∃ ψ : ℝ → W, ψ 0 = view c L φ 0 ∧ (∀ t, ‖ψ t‖ = ‖ψ 0‖) ∧ Runs f R A c ψ ∧ ∀ t, 0 ≤ t → ‖turn (-E * t) • view c L φ (f * t) - ψ t‖ ≤ ∫ s in (0 : ℝ)..t, ‖rest c L A φ (f * s)‖ := by
  obtain ⟨M, hM⟩ := Lawstands.exists_law (U₀ := R) (K := fun t => force c A (f * t)) law.cont (fun t => force_self _ A _) fun v => (force_cont c A f).clm_apply continuous_const
  refine ⟨fun t => M t (view c L φ 0), (hM.start _).trans (law.start _), fun t => by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map], fun t => hM.moves _ t, fun t t0 => ?_⟩
  have rc := rest_cont c L A φ f
  have tc : Continuous fun s => turn (-E * s) • rest c L A φ (f * s) := (Lawstands.turn_cont (-E)).smul rc
  have k := Coursetime.slip hM law.start (y := fun t => turn (-E * t) • view c L φ (f * t)) (ρ := fun t => turn (-E * t) • rest c L A φ (f * t)) (fun t => view_moves st c L t) t0 (tc.norm.intervalIntegrable _ _)
  simp only [mul_zero, turn_zero, one_smul, norm_smul, turn_norm, one_mul] at k
  exact k

/-- The square of a mean is at most the mean of the squares. -/
theorem mean_sq {g : ℝ → ℝ} (gc : Continuous g) {P : ℝ} (P0 : 0 < P) : (∫ s in (0 : ℝ)..P, g s) ^ 2 ≤ P * ∫ s in (0 : ℝ)..P, g s ^ 2 := by
  have k := Coursetime.square_mean (u := g) P0.le ((gc.intervalIntegrable 0 P).1) (((gc.pow 2).intervalIntegrable 0 P).1)
  rwa [← intervalIntegral.integral_of_le P0.le, ← intervalIntegral.integral_of_le P0.le] at k

/-- The time of the mark `b`, if there are `L` marks: the `b`-th part of a round of the wave. -/
noncomputable def moment (f : ℝ) (L b : ℕ) : ℝ := b * (2 * Real.pi / (L * f))

/-- **One block**: the squares of the errors at all marks together are at most the mean square of the rest. -/
theorem one_block {f E : ℝ} (f0 : 0 < f) {R : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes R) {A : W →L[ℂ] W} {φ : ℕ → W} (st : Rests f R A E φ) (c : ℕ) {L : ℕ} (L0 : 0 < L) :
    ∃ ψ : ℝ → W, ψ 0 = left c L φ 0 ∧ (∀ t, ‖ψ t‖ = ‖ψ 0‖) ∧ Runs f R A c ψ ∧ ∑ b ∈ Finset.range L, ‖turn (-E * moment f L b) • left c L φ b - ψ (moment f L b)‖ ^ 2 ≤ 2 * Real.pi / f * ∫ s in (0 : ℝ)..2 * Real.pi / f, ‖rest c L A φ (f * s)‖ ^ 2 := by
  obtain ⟨ψ, start, len, sol, near⟩ := one_history law st c L
  have l0 : (0 : ℝ) < L := by exact_mod_cast L0
  have P0 : 0 < 2 * Real.pi / f := by positivity
  set u : ℂ := (((√(L : ℝ))⁻¹ : ℝ) : ℂ) with hu
  have nu : ‖u‖ ^ 2 = (L : ℝ)⁻¹ := by rw [hu, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt l0.le]
  refine ⟨fun t => u • ψ t, ?_, fun t => by rw [norm_smul, norm_smul, len], fun t => ?_, ?_⟩
  · show u • ψ 0 = _
    rw [start, left_view, angle, Nat.cast_zero, zero_mul]
  · have e : (fun t => (R t).symm (u • ψ t)) = u • fun t => (R t).symm (ψ t) := funext fun t => map_smul _ _ _
    show HasDerivAt (fun t => (R t).symm (u • ψ t)) (-Complex.I • (R t).symm (force c A (f * t) (u • ψ t))) t
    rw [e, map_smul (force c A (f * t)), map_smul, smul_comm (-Complex.I)]
    exact (sol t).const_smul u
  have rc := (rest_cont c L A φ f).norm
  have each : ∀ b ∈ Finset.range L, ‖turn (-E * moment f L b) • left c L φ b - u • ψ (moment f L b)‖ ^ 2 ≤ (L : ℝ)⁻¹ * (2 * Real.pi / f * ∫ s in (0 : ℝ)..2 * Real.pi / f, ‖rest c L A φ (f * s)‖ ^ 2) := fun b hb => by
    have t0 : 0 ≤ moment f L b := by unfold moment; positivity
    have tP : moment f L b ≤ 2 * Real.pi / f := by
      have bL : (b : ℝ) ≤ L := by exact_mod_cast (Finset.mem_range.mp hb).le
      have e : (L : ℝ) * (2 * Real.pi / (L * f)) = 2 * Real.pi / f := by field_simp
      rw [moment, ← e]
      exact mul_le_mul_of_nonneg_right bL (by positivity)
    have a : f * moment f L b = angle L b := by rw [moment, angle]; field_simp
    have k := near _ t0
    rw [a] at k
    have mono : ∫ s in (0 : ℝ)..moment f L b, ‖rest c L A φ (f * s)‖ ≤ ∫ s in (0 : ℝ)..2 * Real.pi / f, ‖rest c L A φ (f * s)‖ :=
      intervalIntegral.integral_mono_interval le_rfl t0 tP (Filter.Eventually.of_forall fun _ => norm_nonneg _) (rc.intervalIntegrable _ _)
    rw [left_view, smul_comm, ← smul_sub, norm_smul, mul_pow, nu]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (k.trans mono) 2).trans (mean_sq rc P0)) (by positivity)
  refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ l0.ne', one_mul]

/-- **The same for all blocks**, if the cuts are made where little is lost. `X` bounds the losses at all cuts. -/
theorem all_blocks {f E : ℝ} (f0 : 0 < f) {R : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes R) {A : W →L[ℂ] W} {φ : ℕ → W} (st : Rests f R A E φ) {s L : ℕ} (s0 : 0 < s) (sL : s ≤ L) {X : ℝ} (cut : ∀ I, ∑ i ∈ Finset.range I, loss φ (start s L (i + 1)) ≤ X) :
    ∃ ψ : ℕ → ℝ → W, (∀ i, ψ i 0 = left (start s L i) (size s L i) φ 0 ∧ (∀ t, ‖ψ i t‖ = ‖ψ i 0‖) ∧ Runs f R A (start s L i) (ψ i)) ∧
      ∀ I, ∑ i ∈ Finset.range I, ∑ b ∈ Finset.range (size s L i), ‖turn (-E * moment f (size s L i) b) • left (start s L i) (size s L i) φ b - ψ i (moment f (size s L i) b)‖ ^ 2 ≤ 4 * (2 * Real.pi / f) ^ 2 * ‖A‖ ^ 2 * (L + X) := by
  have sz : ∀ i, 0 < size s L i := fun i => by cases i <;> simp only [size] <;> omega
  choose ψ start' len sol near using fun i => one_block f0 law st (start s L i) (sz i)
  refine ⟨ψ, fun i => ⟨start' i, len i, sol i⟩, fun I => (Finset.sum_le_sum fun i _ => near i).trans ?_⟩
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (all_rests f0 A st.one s0 sL cut I) (by positivity)).trans (le_of_eq ?_)
  ring

/-- **Every strong wave is a clock for the rest of the world.** Take any law `R` of the rest, any bounded quantity `A` by which the wave acts on it, and any state with one exact energy and the finite mean `T` of the number of quanta and one more. Choose the number `L` of marks. Then the numbers of quanta can be cut into blocks `i = 0, 1, 2, …`, the first one with `s ≤ L` numbers and the others with `L` numbers, such that for each block there is *one* solution `ψ i` of Schrödinger's equation in the classical wave that belongs to the block. The state in which the mark `b` leaves the rest is `ψ i` at the time of this mark, up to the turning of its phase. The squares of all errors, in all blocks and at all marks, add up to at most `4 (2 π / f) ^ 2 ‖A‖ ^ 2 (L + 2 T / L)`. The squares of the states add up to one, so this is the mean square error. -/
theorem every_rest {f E T : ℝ} (f0 : 0 < f) {R : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes R) {A : W →L[ℂ] W} {φ : ℕ → W} (st : Rests f R A E φ) (mean : HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖φ n‖ ^ 2) T) {L : ℕ} (L0 : 0 < L) :
    ∃ s, 0 < s ∧ s ≤ L ∧ ∃ ψ : ℕ → ℝ → W, (∀ i, ψ i 0 = left (start s L i) (size s L i) φ 0 ∧ (∀ t, ‖ψ i t‖ = ‖ψ i 0‖) ∧ Runs f R A (start s L i) (ψ i)) ∧
      ∀ I, ∑ i ∈ Finset.range I, ∑ b ∈ Finset.range (size s L i), ‖turn (-E * moment f (size s L i) b) • left (start s L i) (size s L i) φ b - ψ i (moment f (size s L i) b)‖ ^ 2 ≤ 4 * (2 * Real.pi / f) ^ 2 * ‖A‖ ^ 2 * (L + 2 * T / L) := by
  obtain ⟨s, s0, sL, cut⟩ := good_cut mean L0
  exact ⟨s, s0, sL, all_blocks f0 law st s0 sL cut⟩

/-- **Nothing is left out.** The chances of all answers of the first `I` blocks add up to one if `I` grows. -/
theorem all_answers {f E : ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : W →L[ℂ] W} {φ : ℕ → W} (st : Rests f R A E φ) {s L : ℕ} (s0 : 0 < s) (L0 : 0 < L) :
    Filter.Tendsto (fun I => ∑ i ∈ Finset.range I, ∑ b ∈ Finset.range (size s L i), ‖left (start s L i) (size s L i) φ b‖ ^ 2) Filter.atTop (nhds 1) := by
  have e : ∀ I, ∑ i ∈ Finset.range I, ∑ b ∈ Finset.range (size s L i), ‖left (start s L i) (size s L i) φ b‖ ^ 2 = ∑ n ∈ Finset.range (start s L I), ‖φ n‖ ^ 2 := fun I => by
    rw [← blocks_sum]
    exact Finset.sum_congr rfl fun i _ => whole _ _ φ
  simp only [e]
  refine st.one.tendsto_sum_nat.comp (Filter.tendsto_atTop_mono (fun i => ?_) Filter.tendsto_id)
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    show i + 1 ≤ s + L * i
    have := Nat.le_mul_of_pos_left i L0
    omega

omit [CompleteSpace W] in
/-- **The error can be made small.** The wave acts by `l d`, where `l` is the strength of a single quantum, and `l ^ 2 T ≤ G ^ 2` is a bound for the strength of the wave. Then there is a number `L` of marks, at least two and at least `G / l`, for which the number in `every_rest` is at most `4 ‖d‖ ^ 2 (G + l) l`. If `G` is fixed and `l` goes to zero, this goes to zero. -/
theorem small_error {l G T : ℝ} (l0 : 0 < l) (G0 : 0 < G) (strong : l ^ 2 * T ≤ G ^ 2) (d : W →L[ℂ] W) : ∃ L : ℕ, 2 ≤ L ∧ G / l ≤ L ∧ ‖(l : ℂ) • d‖ ^ 2 * (L + 2 * T / L) ≤ 4 * ‖d‖ ^ 2 * ((G + l) * l) := by
  have q0 : 0 < G / l := by positivity
  have up := (Nat.ceil_lt_add_one q0.le).le
  have low := Nat.le_ceil (G / l)
  refine ⟨⌈G / l⌉₊ + 1, Nat.succ_le_succ (Nat.ceil_pos.mpr q0), low.trans (by push_cast; linarith), ?_⟩
  set L : ℝ := ((⌈G / l⌉₊ + 1 : ℕ) : ℝ) with hL
  have Lup : L ≤ G / l + 2 := by rw [hL]; push_cast; linarith
  have Llow : G / l ≤ L := by rw [hL]; push_cast; linarith
  have L0 : 0 < L := q0.trans_le Llow
  have a : l * L ≤ G + 2 * l := by
    have := mul_le_mul_of_nonneg_left Lup l0.le
    rw [mul_add, mul_div_cancel₀ _ l0.ne'] at this
    linarith
  have b : l ^ 2 * (2 * T / L) ≤ 2 * (G * l) := by
    rw [← mul_div_assoc, div_le_iff₀ L0]
    have c : G ≤ l * L := by rwa [div_le_iff₀' l0] at Llow
    have := mul_le_mul_of_nonneg_left c G0.le
    nlinarith
  have n : ‖(l : ℂ) • d‖ ^ 2 = l ^ 2 * ‖d‖ ^ 2 := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have e : l ^ 2 * (L + 2 * T / L) ≤ 4 * ((G + l) * l) := by
    have : l ^ 2 * L ≤ (G + 2 * l) * l := by nlinarith
    nlinarith [mul_pos G0 l0, mul_pos l0 l0]
  rw [n]
  calc l ^ 2 * ‖d‖ ^ 2 * (L + 2 * T / L) = ‖d‖ ^ 2 * (l ^ 2 * (L + 2 * T / L)) := by ring
    _ ≤ ‖d‖ ^ 2 * (4 * ((G + l) * l)) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by ring

#print axioms force_self
#print axioms view_moves
#print axioms one_history
#print axioms mean_sq
#print axioms one_block
#print axioms all_blocks
#print axioms every_rest
#print axioms all_answers
#print axioms small_error
end Anyrest
