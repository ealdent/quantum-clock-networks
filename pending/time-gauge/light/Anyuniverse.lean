import Restmoves
import Sizeclock

/- **The size of a closed universe is a clock for everything in it.** Space is closed and has the same size `a` everywhere. In conformal time the energy of gravity is `- (p ^ 2 + a ^ 2) / 2`, in units of Planck. The content of the universe may be anything: light in any number of waves, matter with infinitely many levels, both acting on each other. It is described by a Hilbert space `W` and by its law `V η = exp (- i h η)` in conformal time, in a universe without masses. The energy `h` may have no bound. The masses act in proportion to the size, by `μ a d` with a bounded quantity `d`. General relativity demands that the whole energy is zero (`Lives`). There is no time in this equation, and no constant appears in it. In the examples that are known to exist, one constant in the energy of the content is fitted. The mass term is the one of fields with spin one half.

**Then the size tells everything in the universe a time** (`every_universe`). The state may contain universes of very different largest sizes. Its levels are cut into blocks, and each block is asked for the conformal time since the big bang. These answers exclude each other (`apart`). For each block there is one solution of Schrödinger's equation for the whole content in a universe with the size `A sin η` (`Tells`). This is the size of a closed universe with radiation in general relativity, with its own largest size `A` for each block. The states in which the answers leave the content are the moments of this solution. This holds for *every* solution with a finite mean square of the size, and the squares of all errors add up to at most `64 π ^ 2 ‖d‖ ^ 2 (G + l) l`, where `l = μ / √2`, and `G` is a bound for the largest size times the mass, in the mean. The content changes at least by as much as the mean energy of the masses, up to an error (`alters`).

The bound is about `223 ‖d‖ ^ 2 μ ^ 2 A` for a universe with the largest size `A` in Planck lengths. It is small only for light particles in a universe that stays small. In the story the masses do not change the course of the size. -/
namespace Anyuniverse
open ContinuousLinearMap Blocks Blockforce Anyrest Restmoves
open OneTime (turn turn_norm turn_add)
open Wavecourse (force)
open Wavedial (turn_conj turn_round turn_zero)
open Sizelife (push levels)
open Sizeclock (Turned Mirror turn_half)
open scoped ComplexConjugate InnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace W] in
/-- **The equation without time for a closed universe with any content.** `φ n` is the state of the content that belongs to the level `n` of the size. The energy `h` of the content appears through its law `V`: the condition says that `φ n` is in the domain of `h` and that `- (p ^ 2 + a ^ 2) φ / 2 + h φ + μ a d φ = 0`. -/
structure Lives (V : ℝ → W ≃ₗᵢ[ℂ] W) (μ : ℝ) (d : W →L[ℂ] W) (φ : ℕ → W) : Prop where
  one : HasSum (fun n => ‖φ n‖ ^ 2) 1
  zero : ∀ n, HasDerivAt (fun η => V η (φ n)) (-Complex.I • ((1 / 2 : ℂ) • (push (push φ) n + Sizedial.size (Sizedial.size φ) n) - (μ : ℂ) • d (Sizedial.size φ n))) 0

/-- **Schrödinger's equation for the whole content of a closed universe**, which has the size `A sin η` at the conformal time `η` since the big bang. -/
def Tells (V : ℝ → W ≃ₗᵢ[ℂ] W) (μ : ℝ) (d : W →L[ℂ] W) (A : ℝ) (χ : ℝ → W) : Prop :=
  ∀ η, HasDerivAt (fun η => (V η).symm (χ η)) (-Complex.I • (V η).symm (((μ * (A * Real.sin η) : ℝ) : ℂ) • d (χ η))) η

/-- The conformal time since the big bang that belongs to the answer `b`, if a round has `L` of them. The first half of the round is the life of the universe. The second half belongs to negative sizes. Under the condition `Sizeclock.Turned` it shows the mirror image of the first half (`one_life`). -/
noncomputable def hour (L b : ℕ) : ℝ := b * (2 * Real.pi / L)

/-- **The answer "block `c`, time `hour L b`"** as a state of the size. -/
noncomputable def tick (c L b n : ℕ) : ℂ := if n ∈ block c L then (((√(L : ℝ))⁻¹ : ℝ) : ℂ) * turn (n * (hour L b - Real.pi / 2)) else 0

/-- The state in which the content is left by this answer. Its square is the chance of the answer. -/
noncomputable def seen (c L : ℕ) (φ : ℕ → W) (b : ℕ) : W := ∑ n ∈ block c L, conj (tick c L b n) • φ n

/-- The same state of the universe, with the phase of the size counted from the big bang. -/
noncomputable def shifted (φ : ℕ → W) (n : ℕ) : W := (Complex.I ^ n) • φ n

theorem root : turn (Real.pi / 2) = Complex.I := by
  rw [turn]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

omit [CompleteSpace W] in
theorem shifted_norm (φ : ℕ → W) (n : ℕ) : ‖shifted φ n‖ = ‖φ n‖ := by
  rw [shifted, norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]

theorem angle_hour {L b : ℕ} (L0 : 0 < L) (le : b ≤ L) : angle L (L - b) = 2 * Real.pi - hour L b := by
  have l : (L : ℝ) ≠ 0 := by exact_mod_cast L0.ne'
  rw [angle, hour, Nat.cast_sub le]
  field_simp

theorem moment_hour {L b : ℕ} (L0 : 0 < L) (le : b ≤ L) : moment 1 L (L - b) = 2 * Real.pi - hour L b := by
  rw [← angle_hour L0 le, moment, angle, mul_one]

theorem tick_mark {c L b : ℕ} (L0 : 0 < L) (le : b ≤ L) (n : ℕ) : conj (tick c L b n) = conj (mark c L (L - b) n) * Complex.I ^ n := by
  rw [tick, mark]
  split_ifs
  · have e : -((n : ℝ) * (hour L b - Real.pi / 2)) + n * (2 * Real.pi) = n * (Real.pi / 2) + n * (2 * Real.pi - hour L b) := by ring
    rw [map_mul, map_mul, turn_conj, turn_conj, neg_neg, angle_hour L0 le, ← root, Wavedial.turn_pow, mul_assoc, ← turn_add, ← e, turn_add, turn_round, one_mul]
  · simp

omit [CompleteSpace W] in
theorem seen_left {c L b : ℕ} (L0 : 0 < L) (le : b ≤ L) (φ : ℕ → W) : seen c L φ b = left c L (shifted φ) (L - b) :=
  Finset.sum_congr rfl fun n _ => by rw [tick_mark L0 le, shifted, smul_smul]

/-- **The answers of one block exclude each other.** -/
theorem apart {c L b b' : ℕ} (hb : 1 ≤ b ∧ b ≤ L) (hb' : 1 ≤ b' ∧ b' ≤ L) : ∑ n ∈ block c L, conj (tick c L b n) * tick c L b' n = if b = b' then 1 else 0 := by
  have L0 : 0 < L := by omega
  have e : ∀ n, conj (tick c L b n) * tick c L b' n = conj (mark c L (L - b) n) * mark c L (L - b') n := fun n => by
    have k := congrArg conj (tick_mark (c := c) L0 hb'.2 n)
    rw [Complex.conj_conj, map_mul, Complex.conj_conj, map_pow, Complex.conj_I] at k
    have u : Complex.I ^ n * (-Complex.I) ^ n = 1 := by rw [← mul_pow]; simp
    rw [tick_mark L0 hb.2, k]
    linear_combination conj (mark c L (L - b) n) * mark c L (L - b') n * u
  rw [Finset.sum_congr rfl fun n _ => e n, exclusive (by omega) (by omega)]
  by_cases h : b = b'
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

/-- Answers of different blocks exclude each other. -/
theorem strangers {c c' L L' : ℕ} (other : Disjoint (block c L) (block c' L')) (b b' n : ℕ) : conj (tick c L b n) * tick c' L' b' n = 0 := by
  by_cases h : n ∈ block c L
  · rw [tick, tick, if_neg (Finset.disjoint_left.mp other h), mul_zero]
  · rw [tick, if_neg h, map_zero, zero_mul]

/-- What the masses do to the content, as the force of a wave. -/
noncomputable def pull (d : W →L[ℂ] W) : W →L[ℂ] W := (-Complex.I) • d

omit [CompleteSpace W] in
theorem pull_norm (d : W →L[ℂ] W) : ‖pull d‖ = ‖d‖ := by rw [pull, norm_smul, norm_neg, Complex.norm_I, one_mul]

theorem pull_back {d : W →L[ℂ] W} (sym : adjoint d = d) (l : ℝ) : adjoint ((l : ℂ) • pull d) = (l * Complex.I : ℂ) • d := by
  rw [pull, LinearIsometryEquiv.map_smulₛₗ, LinearIsometryEquiv.map_smulₛₗ, sym, Complex.conj_ofReal, smul_smul, map_neg, Complex.conj_I, neg_neg]

theorem acts_mass {d : W →L[ℂ] W} (sym : adjoint d = d) (μ : ℝ) (φ : ℕ → W) (n : ℕ) :
    acts (((μ / √2 : ℝ) : ℂ) • pull d) (shifted φ) n = -(Complex.I ^ n • (μ : ℂ) • d (Sizedial.size φ n)) := by
  have i2 := Complex.I_sq
  rw [acts, pull_back sym]
  simp only [pull, shifted, Sizedial.size, map_smul, map_add, ContinuousLinearMap.smul_apply]
  rcases n with _ | n
  · simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, zero_add, pow_one, pow_zero, one_smul]
    push_cast
    match_scalars
    linear_combination (μ / (√2 : ℂ) * √1) * i2
  · simp only [Nat.add_sub_cancel]
    push_cast
    match_scalars
    · ring
    · linear_combination (μ / (√2 : ℂ) * (√((n : ℝ) + 1 + 1) : ℂ) * Complex.I ^ (n + 1)) * i2

/-- The law of the content, run backwards. The energy of the size is negative, so the size turns the other way than a wave of light. -/
noncomputable def back (V : ℝ → W ≃ₗᵢ[ℂ] W) (t : ℝ) : W ≃ₗᵢ[ℂ] W := V (-t)

omit [CompleteSpace W] in
theorem back_goes {V : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes V) : Goes (back V) where
  start v := by rw [back, neg_zero, law.start]
  group s t v := by rw [back, neg_add, law.group]; rfl
  cont v := (law.cont v).comp continuous_neg

omit [CompleteSpace W] in
theorem undo {V : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes V) (t : ℝ) (v : W) : (V t).symm v = V (-t) v := by
  apply (V t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← law.group, add_neg_cancel, law.start]

omit [CompleteSpace W] in
/-- The content goes on by its own law from any time, if it does so at the time zero. -/
theorem goes_on {V : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes V) {x y : W} (h : HasDerivAt (fun η => V η x) y 0) (s : ℝ) : HasDerivAt (fun η => V η x) (V s y) s := by
  have e : (fun η => V η x) = fun η => V s (V (η - s) x) := funext fun η => by rw [← law.group, add_sub_cancel]
  have k : HasDerivAt (fun η => V (η - s) x) y s := HasDerivAt.comp_sub_const s s (by rwa [sub_self])
  rw [e]
  exact (((V s).toContinuousLinearEquiv : W →L[ℂ] W).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s k

/-- **The size is a clock of the kind of `Anyrest`.** The constraint of general relativity has the form of the equation for a wave of light and the rest of the world. -/
theorem lives_rests {V : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes V) {μ : ℝ} {d : W →L[ℂ] W} (sym : adjoint d = d) {φ : ℕ → W} (u : Lives V μ d φ) : Rests 1 (back V) (((μ / √2 : ℝ) : ℂ) • pull d) (-1 / 2) (shifted φ) where
  one := by simpa only [shifted_norm] using u.one
  rule n s := by
    have a : ∀ v, (back V s).symm v = V s v := fun v => by rw [back, undo law, neg_neg]
    have k := goes_on law (u.zero n) s
    rw [levels] at k
    have t : HasDerivAt (fun s : ℝ => turn ((1 * n - -1 / 2) * s)) (Complex.I * ((1 * n - -1 / 2 : ℝ) : ℂ) * turn ((1 * n - -1 / 2) * s)) s := by
      have := (((hasDerivAt_id s).ofReal_comp.const_mul ((1 * n - -1 / 2 : ℝ) : ℂ)).mul_const Complex.I).cexp
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      · simp only [turn, id, Complex.ofReal_mul, Complex.ofReal_one, mul_one]
        ring
      · simp only [turn, id, Complex.ofReal_mul]
    have whole := t.smul (k.const_smul (Complex.I ^ n))
    refine (whole.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · simp only [Pi.smul_apply]
      rw [a, acts_mass sym, map_neg, map_smul (V s) (Complex.I ^ n), map_smul (V s) (-Complex.I), map_sub, map_smul (V s) ((n : ℂ) + 1 / 2)]
      push_cast
      module
    · show _ = _
      simp only [back, undo law, neg_neg, shifted, map_smul]
      rfl

/-- The force of the masses, seen from the big bang. -/
theorem pull_force {d : W →L[ℂ] W} (sym : adjoint d = d) {μ : ℝ} (c : ℕ) (η : ℝ) (v : W) :
    force c (((μ / √2 : ℝ) : ℂ) • pull d) (1 * (2 * Real.pi - η)) v = -(((μ * (√(2 * c) * Real.sin η) : ℝ) : ℂ) • d v) := by
  have i2 := Complex.I_sq
  have two : (√2 : ℂ) * √2 = 2 := by exact_mod_cast Real.mul_self_sqrt zero_le_two
  have z : (√2 : ℂ) ≠ 0 := by
    have := (Real.sqrt_pos.mpr (zero_lt_two (α := ℝ))).ne'
    exact_mod_cast this
  have t1 : turn (1 * (2 * Real.pi - η)) = Real.cos η - Real.sin η * Complex.I := by
    have := turn_round 1
    rw [Nat.cast_one] at this
    rw [mul_sub, sub_eq_add_neg, turn_add, this, one_mul, mul_one, turn]
    push_cast
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have t2 : turn (-(1 * (2 * Real.pi - η))) = Real.cos η + Real.sin η * Complex.I := by
    rw [← turn_conj, t1, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [force, pull_back sym, t1, t2, Real.sqrt_mul zero_le_two]
  simp only [pull, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply]
  push_cast
  match_scalars
  field_simp
  linear_combination (2 * (√(c : ℝ) : ℂ) * μ * Complex.sin η) * i2 + (√(c : ℝ) : ℂ) * μ * Complex.sin η * two

/-- A solution for the clock, run backwards from the end of the round, is a story of the content since the big bang. -/
theorem runs_tells {V : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes V) {μ : ℝ} {d : W →L[ℂ] W} (sym : adjoint d = d) {c : ℕ} {ψ : ℝ → W} (sol : Runs 1 (back V) (((μ / √2 : ℝ) : ℂ) • pull d) c ψ) : Tells V μ d √(2 * c) (fun η => ψ (2 * Real.pi - η)) := fun η => by
  have b : ∀ t v, (back V t).symm v = V t v := fun t v => by rw [back, undo law, neg_neg]
  have k := sol (2 * Real.pi - η)
  simp only [b] at k
  rw [pull_force sym] at k
  have m := (k.scomp η ((hasDerivAt_id η).const_sub (2 * Real.pi)))
  have q := ((((V (-(2 * Real.pi))).toContinuousLinearEquiv : W →L[ℂ] W).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt η m)
  have e : ∀ (x : ℝ) (v : W), V (-(2 * Real.pi)) (V (2 * Real.pi - x) v) = (V x).symm v := fun x v => by
    rw [undo law, ← law.group]
    congr 2
    ring
  refine (q.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (e x _).symm)
  show V (-(2 * Real.pi)) ((-1 : ℝ) • (-Complex.I • V (2 * Real.pi - η) (-_))) = _
  rw [neg_one_smul, map_neg, map_neg, map_smul, map_neg, e, smul_neg, neg_neg]

omit [CompleteSpace W] in
/-- The marks of a round, counted from the other end. -/
theorem turned_sum {M : Type*} [AddCommMonoid M] (L : ℕ) (F : ℕ → M) : ∑ b ∈ Finset.Icc 1 L, F (L - b) = ∑ k ∈ Finset.range L, F k := by
  refine Finset.sum_nbij' (fun b => L - b) (fun k => L - k) ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢ <;> try omega

/-- **How much the content changes.** In each block `i` of largest size `A = √(2 start s L i)` the answer of the content to `d` at each time is compared with its answer at the end of the round, when the size is zero. Each answer contains the chance of its time. The changes are added up with the weight `μ A`. -/
noncomputable def alters (s L : ℕ) (μ : ℝ) (d : W →L[ℂ] W) (φ : ℕ → W) (I : ℕ) : ℝ :=
  ∑ i ∈ Finset.range I, μ * √(2 * start s L i) * ∑ b ∈ Finset.Icc 1 (size s L i), ‖⟪seen (start s L i) (size s L i) φ b, d (seen (start s L i) (size s L i) φ b)⟫_ℂ - ⟪seen (start s L i) (size s L i) φ (size s L i), d (seen (start s L i) (size s L i) φ (size s L i))⟫_ℂ‖

theorem size_pos {s L : ℕ} (s0 : 0 < s) (L0 : 0 < L) (i : ℕ) : 0 < size s L i := by
  cases i <;> simp only [size] <;> assumption

omit [CompleteSpace W] in
theorem alters_changes {s L : ℕ} (s0 : 0 < s) (L0 : 0 < L) {μ : ℝ} (μ0 : 0 < μ) (d : W →L[ℂ] W) (φ : ℕ → W) (I : ℕ) : changes s L (((μ / √2 : ℝ) : ℂ) • pull d) (shifted φ) I = alters s L μ d φ I := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have sz := size_pos s0 L0 i
  have l0 : 0 ≤ μ / √2 := by positivity
  have an : ∀ b, b ≤ size s L i → answer (start s L i) (size s L i) (((μ / √2 : ℝ) : ℂ) • pull d) (shifted φ) (size s L i - b) = (((μ / √2 : ℝ) : ℂ) * -Complex.I) * ⟪seen (start s L i) (size s L i) φ b, d (seen (start s L i) (size s L i) φ b)⟫_ℂ := fun b le => by
    rw [answer, ← seen_left sz le, pull, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, inner_smul_right, inner_smul_right, mul_assoc]
  have last := an (size s L i) le_rfl
  rw [Nat.sub_self] at last
  rw [← turned_sum (size s L i) fun k => ‖answer (start s L i) (size s L i) (((μ / √2 : ℝ) : ℂ) • pull d) (shifted φ) k - answer (start s L i) (size s L i) (((μ / √2 : ℝ) : ℂ) • pull d) (shifted φ) 0‖]
  have each : ∀ b ∈ Finset.Icc 1 (size s L i), ‖answer (start s L i) (size s L i) (((μ / √2 : ℝ) : ℂ) • pull d) (shifted φ) (size s L i - b) - answer (start s L i) (size s L i) (((μ / √2 : ℝ) : ℂ) • pull d) (shifted φ) 0‖ = μ / √2 * ‖⟪seen (start s L i) (size s L i) φ b, d (seen (start s L i) (size s L i) φ b)⟫_ℂ - ⟪seen (start s L i) (size s L i) φ (size s L i), d (seen (start s L i) (size s L i) φ (size s L i))⟫_ℂ‖ := fun b hb => by
    rw [an b (Finset.mem_Icc.mp hb).2, last, ← mul_sub, norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg l0]
  rw [Finset.sum_congr rfl each, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  have two : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have z : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [Real.sqrt_mul zero_le_two]
  field_simp
  linear_combination -(√(start s L i : ℝ)) * two

/-- **The energy of the masses** in the level `n` of the size. All of them together add up to the mean energy of the masses in the state. -/
noncomputable def heavy (μ : ℝ) (d : W →L[ℂ] W) (φ : ℕ → W) (n : ℕ) : ℂ := ⟪φ n, (μ : ℂ) • d (Sizedial.size φ n)⟫_ℂ

theorem heavy_between {d : W →L[ℂ] W} (sym : adjoint d = d) (μ : ℝ) (φ : ℕ → W) (n : ℕ) : between (((μ / √2 : ℝ) : ℂ) • pull d) (shifted φ) n = -heavy μ d φ n := by
  have u : conj (Complex.I ^ n) * Complex.I ^ n = 1 := by rw [map_pow, Complex.conj_I, ← mul_pow]; simp
  rw [between, acts_mass sym, shifted, inner_neg_right, inner_smul_left, inner_smul_right, ← mul_assoc, u, one_mul, heavy]

/-- **The size of a closed universe is a clock for everything in it.** The content is anything, with any law `V`. The masses act on it by `μ a d`, in proportion to the size `a`. `φ` is *any* solution of the equation without time, with a finite mean square of the size. `2 T - 1` is the mean of `a ^ 2 + p ^ 2` and one more, so `μ √(2 T)` is about the largest size in units of the Compton wavelength, and `2 G` bounds it. Then there are a number `L` of answers for a round and cuts between the levels of the size for which both is true.
* For each block `i` there is one story `χ i` of the whole content: a solution of Schrödinger's equation in the universe with the size `√(2 start s L i) sin η`, which begins with a big bang at `η = 0` and ends with a big crunch at `η = π`. If the size shows the time `hour b`, the content is left in the state `χ i` at this time, up to the turning of its phase. The squares of all errors add up to at most `64 π ^ 2 ‖d‖ ^ 2 (G + l) l` with `l = μ / √2`, while the squares of all states add up to one.
* The changes of the content are at least the mean energy of the masses, up to the error `√(32 ‖d‖ ^ 2 (G + l) l)` and up to any `ε`, if enough blocks are counted.
Both errors go to zero if the mass goes to zero in units of Planck, while the sizes in units of the Compton wavelength keep their bound. -/
theorem every_universe {V : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes V) {μ : ℝ} (μ0 : 0 < μ) {d : W →L[ℂ] W} (sym : adjoint d = d) {φ : ℕ → W} (u : Lives V μ d φ) {T G : ℝ} (G0 : 0 < G) (mean : HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖φ n‖ ^ 2) T) (bound : (μ / √2) ^ 2 * T ≤ G ^ 2) :
    ∃ L s : ℕ, 2 ≤ L ∧ G / (μ / √2) ≤ L ∧ 0 < s ∧ s ≤ L ∧
      (∃ χ : ℕ → ℝ → W, (∀ i, Tells V μ d √(2 * start s L i) (χ i)) ∧
        ∀ I, ∑ i ∈ Finset.range I, ∑ b ∈ Finset.Icc 1 (size s L i), ‖turn ((2 * Real.pi - hour (size s L i) b) / 2) • seen (start s L i) (size s L i) φ b - χ i (hour (size s L i) b)‖ ^ 2 ≤ 64 * Real.pi ^ 2 * ‖d‖ ^ 2 * ((G + μ / √2) * (μ / √2))) ∧
      ∀ ε, 0 < ε → ∃ I₀, ∀ I, I₀ ≤ I → ‖∑' n, heavy μ d φ n‖ ≤ alters s L μ d φ I + √(32 * ‖d‖ ^ 2 * ((G + μ / √2) * (μ / √2))) + ε := by
  obtain ⟨L, s, L2, many, s0, sL, ⟨ψ, sol, near⟩, moves⟩ := clock_and_change one_pos (by positivity : 0 < μ / √2) G0 (back_goes law) (pull d) (lives_rests law sym u) (by simpa only [shifted_norm] using mean) bound
  refine ⟨L, s, L2, many, s0, sL, ⟨fun i η => ψ i (2 * Real.pi - η), fun i => runs_tells law sym (sol i).2.2, fun I => ?_⟩, fun ε ε0 => ?_⟩
  · refine (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans ((near I).trans (le_of_eq ?_))
    · have sz := size_pos s0 (by omega : 0 < L) i
      rw [← turned_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have le := (Finset.mem_Icc.mp hb).2
      rw [moment_hour sz le, seen_left sz le, show -(-1 / 2 : ℝ) * (2 * Real.pi - hour (size s L i) b) = (2 * Real.pi - hour (size s L i) b) / 2 by ring]
    · rw [pull_norm]
      ring
  · obtain ⟨I₀, h⟩ := moves ε ε0
    refine ⟨I₀, fun I hI => ?_⟩
    have k := h I hI
    rwa [alters_changes s0 (by omega) μ0, pull_norm, tsum_congr (heavy_between sym μ φ), tsum_neg, norm_neg] at k

/-- **Nothing is left out.** The chances of all answers add up to one. -/
theorem all_times {V : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes V) {μ : ℝ} {d : W →L[ℂ] W} (sym : adjoint d = d) {φ : ℕ → W} (u : Lives V μ d φ) {s L : ℕ} (s0 : 0 < s) (L0 : 0 < L) :
    Filter.Tendsto (fun I => ∑ i ∈ Finset.range I, ∑ b ∈ Finset.Icc 1 (size s L i), ‖seen (start s L i) (size s L i) φ b‖ ^ 2) Filter.atTop (nhds 1) := by
  refine (all_answers (lives_rests law sym u) s0 L0).congr fun I => Finset.sum_congr rfl fun i _ => ?_
  rw [← turned_sum]
  exact Finset.sum_congr rfl fun b hb => by rw [seen_left (size_pos s0 L0 i) (Finset.mem_Icc.mp hb).2]

omit [CompleteSpace W] in
/-- **One life is all.** A size cannot be negative, and the state is fixed by its part with positive size (`Sizeclock.Turned`). Then the second half of a round shows the mirror image of the first half and nothing new. -/
theorem one_life {S : W →L[ℂ] W} {s : ℂ} {φ : ℕ → W} (turned : Turned S s φ) {J : ℕ} (J0 : 0 < J) (c b : ℕ) : S (seen c (2 * J) φ b) = s • seen c (2 * J) φ (b + J) := by
  rw [seen, seen, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have j : (J : ℝ) ≠ 0 := by exact_mod_cast J0.ne'
  have m : tick c (2 * J) (b + J) n = tick c (2 * J) b n * (-1) ^ n := by
    rw [tick, tick, if_pos hn, if_pos hn, mul_assoc, ← turn_half, ← turn_add, hour, hour]
    congr 2
    push_cast
    field_simp
    ring
  have r : conj ((-1 : ℂ) ^ n) = (-1) ^ n := by rw [map_pow, map_neg, map_one]
  rw [map_smul, turned, m, map_mul, r, smul_smul, smul_smul]
  congr 1
  ring

#print axioms root
#print axioms shifted_norm
#print axioms angle_hour
#print axioms moment_hour
#print axioms tick_mark
#print axioms seen_left
#print axioms apart
#print axioms strangers
#print axioms pull_norm
#print axioms pull_back
#print axioms acts_mass
#print axioms back_goes
#print axioms undo
#print axioms goes_on
#print axioms lives_rests
#print axioms pull_force
#print axioms runs_tells
#print axioms turned_sum
#print axioms size_pos
#print axioms alters_changes
#print axioms heavy_between
#print axioms every_universe
#print axioms all_times
#print axioms one_life
end Anyuniverse
