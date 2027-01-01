import Clocksagree
import Anyuniverse

/- **The size of the universe and a wave of light in it, asked together.** Take a closed universe as in `Anyuniverse`. One wave of light in it is singled out, with the frequency `ν` in conformal time. Everything else in the universe is the rest: all other waves, also infinitely many, and matter with any law. The masses act on the rest in proportion to the size, and the wave acts on it by any bounded quantity. The whole energy is zero (`Shares`), so nothing in the whole ever changes.

Ask the size and the wave together. Let the size go on as the size of a closed universe does, and let the wave go on with its frequency. Then the rest follows Schrödinger's equation in a universe of this size and in this classical wave (`common_life`). The life from the big bang to the big crunch is the stretch of conformal time from `0` to `π`. The chance to find the size and the wave at places that have gone on together stays the same. So if the wave is tied to the size, it stays tied, and everything else follows Schrödinger's equation with both. That they are tied is not shown. If the frequency `ν` is in no simple ratio to the course of the size, all pairs of places are about equally likely in examples. -/
namespace Sizewave
open ContinuousLinearMap Blocks Blockforce Anyrest Restmoves Commonhands Clocksagree Anyuniverse
open OneTime (turn turn_norm turn_add)
open Wavecourse (force)
open Wavedial (turn_conj turn_zero turn_round)
open Sizelife (push levels)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The equation without time for a closed universe with one wave of light and anything else.** `φ n m` is the state of the rest that belongs to the level `n` of the size and to `m` quanta of the wave. The energy `h` of the rest appears through its law `V`: the condition says that `φ n m` is in the domain of `h` and that `- (p ^ 2 + a ^ 2) φ / 2 + ν m φ + h φ + μ a d φ` and what the wave does to the rest add up to zero. -/
structure Shares (ν : ℝ) (V : ℝ → W ≃ₗᵢ[ℂ] W) (μ : ℝ) (d B : W →L[ℂ] W) (φ : ℕ → ℕ → W) : Prop where
  one : HasSum (fun p : ℕ × ℕ => ‖φ p.1 p.2‖ ^ 2) 1
  zero : ∀ n m, HasDerivAt (fun η => V η (φ n m)) (-Complex.I • ((1 / 2 : ℂ) • (push (push fun n => φ n m) n + Sizedial.size (Sizedial.size fun n => φ n m) n) - ((ν * m : ℝ) : ℂ) • φ n m - (μ : ℂ) • d (Sizedial.size (fun n => φ n m) n) - acts B (φ n) m)) 0

/-- The same state, with the phase of the size counted from the big bang. -/
noncomputable def since (φ : ℕ → ℕ → W) (n m : ℕ) : W := (Complex.I ^ n) • φ n m

/-- What the masses do, as the force of a wave. The energy of the size is negative, so its hand goes backwards and the sign is the other one. -/
noncomputable def weigh (μ : ℝ) (d : W →L[ℂ] W) : W →L[ℂ] W := ((μ / √2 : ℝ) : ℂ) • -pull d

theorem weigh_acts {d : W →L[ℂ] W} (sym : adjoint d = d) (μ : ℝ) (φ : ℕ → ℕ → W) (n m : ℕ) : acts (weigh μ d) (fun n => since φ n m) n = Complex.I ^ n • (μ : ℂ) • d (Sizedial.size (fun n => φ n m) n) := by
  have k := acts_mass sym μ (fun n => φ n m) n
  have e : acts (weigh μ d) (fun n => since φ n m) n = -acts (((μ / √2 : ℝ) : ℂ) • pull d) (shifted fun n => φ n m) n := by
    simp only [acts, weigh, smul_neg, map_neg, ContinuousLinearMap.neg_apply, neg_add]
    rfl
  rw [e, k, neg_neg]

theorem since_acts (B : W →L[ℂ] W) (φ : ℕ → ℕ → W) (n m : ℕ) : acts B (since φ n) m = Complex.I ^ n • acts B (φ n) m := by
  simp only [acts, since, map_smul, smul_add]
  rw [smul_comm (Complex.I ^ n), smul_comm (Complex.I ^ n)]

/-- **The force of the masses** in a universe that has the size `A sin η` at the conformal time `η` since the big bang, with `A = √(2 c)`. -/
theorem weigh_force {d : W →L[ℂ] W} (sym : adjoint d = d) (μ : ℝ) (c : ℕ) (η : ℝ) (v : W) : force c (weigh μ d) (-η) v = ((μ * (√(2 * c) * Real.sin η) : ℝ) : ℂ) • d v := by
  have k := pull_force sym (μ := μ) c η v
  have t : turn (1 * (2 * Real.pi - η)) = turn (-η) := by
    have := turn_round 1
    rw [Nat.cast_one] at this
    rw [mul_sub, sub_eq_add_neg, turn_add, this, one_mul, mul_one]
  have t' : turn (-(1 * (2 * Real.pi - η))) = turn (-(-η)) := by rw [← turn_conj, t, turn_conj]
  have e : force c (weigh μ d) (-η) v = -force c (((μ / √2 : ℝ) : ℂ) • pull d) (1 * (2 * Real.pi - η)) v := by
    rw [force, force, t, t']
    simp only [weigh, smul_neg, map_neg, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply]
    module
  rw [e, k, neg_neg]

/-- **Size and wave are two clocks in the sense of `Commonhands`.** -/
theorem shares_both {ν : ℝ} {V : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes V) {μ : ℝ} {d B : W →L[ℂ] W} (sym : adjoint d = d) {φ : ℕ → ℕ → W} (u : Shares ν V μ d B φ) : Both (-1) ν V (weigh μ d) B (1 / 2) (since φ) where
  one := by
    have e : ∀ n m, ‖since φ n m‖ = ‖φ n m‖ := fun n m => by rw [since, norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
    simpa only [e] using u.one
  rule n m s := by
    have k := (goes_on law (u.zero n m) (-s)).scomp s (hasDerivAt_neg s)
    rw [levels] at k
    have t : HasDerivAt (fun s : ℝ => turn ((-1 * n + ν * m - 1 / 2) * s)) (Complex.I * ((-1 * n + ν * m - 1 / 2 : ℝ) : ℂ) * turn ((-1 * n + ν * m - 1 / 2) * s)) s := by
      have := (((hasDerivAt_id s).ofReal_comp.const_mul ((-1 * n + ν * m - 1 / 2 : ℝ) : ℂ)).mul_const Complex.I).cexp
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      · simp only [turn, id, Complex.ofReal_mul, Complex.ofReal_one, mul_one]
        ring
      · simp only [turn, id, Complex.ofReal_mul]
    have whole := t.smul (k.const_smul (Complex.I ^ n))
    refine (whole.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · simp only [Pi.smul_apply, Function.comp_apply]
      rw [weigh_acts sym, since_acts, undo law, map_add, map_smul (V (-s)) (Complex.I ^ n), map_smul (V (-s)) (Complex.I ^ n), map_smul (V (-s)) (-Complex.I), map_sub, map_sub, map_sub, map_smul (V (-s)) ((n : ℂ) + 1 / 2), map_smul (V (-s)) ((ν * m : ℝ) : ℂ)]
      push_cast
      module
    · show _ = _
      simp only [undo law, since, map_smul]
      rfl

/-- **The rest of the universe along the common course of the size and a wave of light.** The rest of the universe is anything with any law `V`. The masses act on it by `μ a d`, and the wave with the frequency `ν` acts on it by `k b`, where `k` is the strength of a single quantum. `φ` is *any* solution of the equation without time, with finite means of the level of the size and of the number of quanta. `G` bounds the largest size in units of the Compton wavelength, divided by 2, and `H` the strength of the wave, both in the mean. Then the levels of the size and the numbers of quanta can be cut into blocks such that for each pair of blocks and each place `p`, `q` of both hands at the start there is *one* story `ψ` of the rest.
* It obeys Schrödinger's equation in a universe of the size `√(2 start s L i) sin η`, where `η = t - angle p` is the conformal time since the big bang, and in the classical wave. For `p = 0` it begins with the big bang, and the big crunch is at `t = π`.
* After any time `t` the size is asked for the time `η`, and the wave for the phase that has gone on by `ν t`. The state in which these answers leave the rest is `ψ t`, up to the turning of its phase. The squares of all errors add up to at most `(t ε) ^ 2`.
* The chances of the places of the hands change by at most `2 t ε`, all changes added up. So the size and the wave go on together.
Here `ε = 8 √(‖d‖ ^ 2 (G + l) l + ‖b‖ ^ 2 (H + k) k)` with `l = μ / √2`. It goes to zero with `μ` and `k` if `G` and `H` stay the same. -/
theorem common_life {ν μ k G H TA TB : ℝ} (μ0 : 0 < μ) (k0 : 0 < k) (G0 : 0 < G) (H0 : 0 < H) {V : ℝ → W ≃ₗᵢ[ℂ] W} (law : Goes V) {d b : W →L[ℂ] W} (sym : adjoint d = d) {φ : ℕ → ℕ → W} (u : Shares ν V μ d ((k : ℂ) • b) φ) (meanA : HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) * ‖φ p.1 p.2‖ ^ 2) TA) (meanB : HasSum (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) * ‖φ p.1 p.2‖ ^ 2) TB) (boundA : (μ / √2) ^ 2 * TA ≤ G ^ 2) (boundB : k ^ 2 * TB ≤ H ^ 2) :
    ∃ L M s s' : ℕ, G / (μ / √2) ≤ L ∧ H / k ≤ M ∧ 0 < s ∧ s ≤ L ∧ 0 < s' ∧ s' ≤ M ∧ ∃ ψ : ℕ → ℕ → ℕ → ℕ → ℝ → W,
      (∀ i j p q, ψ i j p q 0 = shown (start s L i) (size s L i) (start s' M j) (size s' M j) (since φ) (angle (size s L i) p) (angle (size s' M j) q) ∧
        ∀ t, HasDerivAt (fun t => (V t).symm (ψ i j p q t)) (-Complex.I • (V t).symm (((μ * (√(2 * start s L i) * Real.sin (t - angle (size s L i) p)) : ℝ) : ℂ) • d (ψ i j p q t) + force (start s' M j) ((k : ℂ) • b) (angle (size s' M j) q + ν * t) (ψ i j p q t))) t) ∧
      ∀ (I J : ℕ) (t : ℝ), 0 ≤ t →
        ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (size s L i), ∑ q ∈ Finset.range (size s' M j),
          ‖turn (-(1 / 2) * t) • shown (start s L i) (size s L i) (start s' M j) (size s' M j) (since φ) (angle (size s L i) p + -1 * t) (angle (size s' M j) q + ν * t) - ψ i j p q t‖ ^ 2 ≤ (t * (8 * √(‖d‖ ^ 2 * ((G + μ / √2) * (μ / √2)) + ‖b‖ ^ 2 * ((H + k) * k)))) ^ 2 ∧
        ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (size s L i), ∑ q ∈ Finset.range (size s' M j),
          |‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) (since φ) (angle (size s L i) p + -1 * t) (angle (size s' M j) q + ν * t)‖ ^ 2 - ‖shown (start s L i) (size s L i) (start s' M j) (size s' M j) (since φ) (angle (size s L i) p) (angle (size s' M j) q)‖ ^ 2| ≤ 2 * (t * (8 * √(‖d‖ ^ 2 * ((G + μ / √2) * (μ / √2)) + ‖b‖ ^ 2 * ((H + k) * k)))) := by
  have e : ∀ n m, ‖since φ n m‖ = ‖φ n m‖ := fun n m => by rw [since, norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
  obtain ⟨L, M, s, s', many, many', s0, sL, s0', sM, ψ, story, near⟩ := two_clocks (by positivity : 0 < μ / √2) k0 G0 H0 law (a := -pull d) (shares_both law sym u) (by simpa only [e] using meanA) (by simpa only [e] using meanB) boundA boundB
  rw [norm_neg, pull_norm] at near
  refine ⟨L, M, s, s', many, many', s0, sL, s0', sM, ψ, fun i j p q => ⟨(story i j p q).begins, fun t => ?_⟩, near⟩
  have k := (story i j p q).follows t
  have a : angle (size s L i) p + -1 * t = -(t - angle (size s L i) p) := by ring
  rw [a] at k
  have w := weigh_force sym μ (start s L i) (t - angle (size s L i) p) (ψ i j p q t)
  rw [weigh] at w
  rwa [w] at k

#print axioms weigh_acts
#print axioms since_acts
#print axioms weigh_force
#print axioms shares_both
#print axioms common_life
end Sizewave
