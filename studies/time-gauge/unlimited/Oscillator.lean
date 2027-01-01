import Quanta
import Canonical

/- **One gravitational wave meets the assumptions.** The main theorem asks for bounds in the quiet state of a wave, and for nothing else about the size of its energy. This file proves the bounds
   for a field f and a momentum g with f g - g f = i. The quiet state q is the state that the operator x f + y g sends to zero. -/
namespace Oscillator
open Complex Set Fields Hush Canonical Quanta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f g q : Op E} {x y : ℂ} {α β α' β' m μ δ : ℝ}

/-- The operator that takes one quantum away. -/
noncomputable def lower (x y : ℂ) (f g : Op E) : Op E := x • f + y • g

/-- q is the quiet state of the oscillator f, g for the two numbers x and y. -/
structure Ground (x y : ℂ) (f g q : Op E) : Prop where
  pair : Pair f g
  unit : x * (starRingEnd ℂ) y - (starRingEnd ℂ) x * y = -I
  asks : Asks q
  none : lower x y f g * q = 0

theorem Ground.empty (h : Ground x y f g q) : Empty (lower x y f g) (lower ((starRingEnd ℂ) x) ((starRingEnd ℂ) y) f g) q := by
  refine ⟨fun u v => ?_, ?_, h.none, h.asks⟩
  · simp only [lower, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    rw [h.pair.symf, h.pair.symg]
  · have e : lower x y f g * lower ((starRingEnd ℂ) x) ((starRingEnd ℂ) y) f g - lower ((starRingEnd ℂ) x) ((starRingEnd ℂ) y) f g * lower x y f g = (x * (starRingEnd ℂ) y - (starRingEnd ℂ) x * y) • (f * g - g * f) := by
      unfold lower; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
    rw [h.unit, h.pair.ccr, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at e
    rw [← e]; abel

/-- The energy of an oscillator, written with its quanta. -/
theorem Ground.energy (h : Ground x y f g q) (α β : ℝ) : P α g + P β f - ((α * normSq x + β * normSq y : ℝ) : ℂ) • 1 =
    energyOf (lower x y f g) (lower ((starRingEnd ℂ) x) ((starRingEnd ℂ) y) f g) (-(α * x ^ 2 + β * y ^ 2)) (α * normSq x + β * normSq y) := by
  set a := lower x y f g with ha
  set b := lower ((starRingEnd ℂ) x) ((starRingEnd ℂ) y) f g with hb
  have ccr := h.empty.ccr
  rw [← ha, ← hb] at ccr
  have u := h.unit
  have ef : f = I • ((starRingEnd ℂ) y • a - y • b) := by
    have : (starRingEnd ℂ) y • a - y • b = (x * (starRingEnd ℂ) y - (starRingEnd ℂ) x * y) • f := by rw [ha, hb]; unfold lower; module
    rw [this, u, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  have eg : g = I • (x • b - (starRingEnd ℂ) x • a) := by
    have : x • b - (starRingEnd ℂ) x • a = (x * (starRingEnd ℂ) y - (starRingEnd ℂ) x * y) • g := by rw [ha, hb]; unfold lower; module
    rw [this, u, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  have nx : (normSq x : ℂ) = (starRingEnd ℂ) x * x := normSq_eq_conj_mul_self
  have ny : (normSq y : ℂ) = (starRingEnd ℂ) y * y := normSq_eq_conj_mul_self
  have im : ∀ X : Op E, (I • X) * (I • X) = -(X * X) := fun X => by rw [smul_mul_assoc, mul_smul_comm, smul_smul, I_mul_I, neg_one_smul]
  have sq : ∀ c d : ℂ, (I • (c • b - d • a)) * (I • (c • b - d • a)) = -(c * c) • (b * b) - (d * d) • (a * a) + (c * d) • (2 • (b * a) + 1) := fun c d => by
    rw [im]; simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, ccr]; module
  have ff : f * f = -(y * y) • (b * b) - ((starRingEnd ℂ) y * (starRingEnd ℂ) y) • (a * a) + (y * (starRingEnd ℂ) y) • (2 • (b * a) + 1) := by
    have : f = -(I • (y • b - (starRingEnd ℂ) y • a)) := by
      conv_lhs => rw [ef]
      module
    rw [← sq, this, neg_mul_neg]
  have gg : g * g = -(x * x) • (b * b) - ((starRingEnd ℂ) x * (starRingEnd ℂ) x) • (a * a) + (x * (starRingEnd ℂ) x) • (2 • (b * a) + 1) := by
    rw [← sq]; conv_lhs => rw [eg]
  unfold P energyOf
  rw [ff, gg]
  push_cast
  rw [nx, ny, pow_two b, pow_two a]
  simp only [map_neg, map_add, map_mul, map_pow, conj_ofReal]
  module

theorem turn_le (α0 : 0 ≤ α) (β0 : 0 ≤ β) : ‖(-(α * x ^ 2 + β * y ^ 2) : ℂ)‖ ≤ α * normSq x + β * normSq y := by
  rw [norm_neg]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_real, norm_real, Real.norm_of_nonneg α0, Real.norm_of_nonneg β0, normSq_eq_norm_sq, normSq_eq_norm_sq]

/-- The energy without its mean, and its rate of change. -/
noncomputable def net (α β m : ℝ) (f g : Op E) : Op E := P α g + P β f - (m : ℂ) • 1

/-- From bounds for the energy alone to bounds with the other zero point. -/
theorem gather {K K' O B : Op E} {w A : ℂ} {m₁ : ℝ} (m0 : 0 ≤ m) (hm : m ≤ μ) (δ0 : 0 ≤ δ) (hd : m₁ ≤ δ / 2 * μ) (asks : Asks q) (eO : O = K + w • 1) (nw : ‖w‖ ≤ 3 * μ) (nA : ‖A‖ ≤ m₁)
    (b1 : Bd (K * q) (2 * m)) (b2 : Bd (K * B) (13 * m)) (b3 : Bd (K * K * q) (13 * m ^ 2)) (b4 : Bd (K * K * K * q) (141 * m ^ 3)) (z2 : Bd B (3 / 2)) (e1 : K' * q = A • B) (n : q * K * q = 0) (n' : q * K' * q = 0) :
    Quiet K K' O q (6 * μ) δ := by
  have μ0 : 0 ≤ μ := m0.trans hm
  have m2 : m ^ 2 ≤ μ ^ 2 := by gcongr
  have m3 : m ^ 3 ≤ μ ^ 3 := by gcongr
  have w0 := norm_nonneg w
  have dμ := mul_nonneg δ0 μ0
  have z0 := asks.le
  have e : ∀ R : Op E, O * R = K * R + w • R := fun R => by rw [eO, add_mul, smul_mul_assoc, one_mul]
  have e2 : O * K * q = K * K * q + w • (K * q) := by rw [mul_assoc, e, mul_assoc]
  have e3 : O * K * K * q = K * K * K * q + w • (K * K * q) := by rw [mul_assoc O K K, mul_assoc O (K * K) q, e]; simp only [mul_assoc]
  have e4 : O * K' * q = A • (K * B + w • B) := by rw [mul_assoc, e1, mul_smul_comm, e]
  refine ⟨asks, n, n', ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [one_mul]; exact z0
  · rw [one_mul]; exact b1.mono (by linarith)
  · rw [one_mul]; exact b3.mono (by nlinarith)
  · rw [one_mul, e1]
    refine (z2.smul A).mono ?_
    calc _ ≤ δ / 2 * μ * (3 / 2) := by gcongr; exact nA.trans hd
      _ ≤ _ := by linarith
  · rw [e]; exact (b1.add (z0.smul w)).mono (by linarith)
  · rw [e2]
    refine (b3.add (b1.smul w)).mono ?_
    calc _ ≤ 13 * μ ^ 2 + 3 * μ * (2 * μ) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg μ]
  · rw [e3]
    refine (b4.add (b3.smul w)).mono ?_
    calc _ ≤ 141 * μ ^ 3 + 3 * μ * (13 * μ ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [pow_nonneg μ0 3]
  · rw [e4]
    refine ((b2.add (z2.smul w)).smul A).mono ?_
    calc _ ≤ δ / 2 * μ * (13 * μ + 3 * μ * (3 / 2)) := by gcongr; exact nA.trans hd
      _ ≤ _ := by nlinarith [mul_nonneg dμ μ0]

/-- **A real gravitational wave has a quiet state in the sense of the main theorem.** μ is a bound for the mean energy m, and the strengths fall at most at the rate δ/2. -/
theorem Ground.quiet (h : Ground x y f g q) (α0 : 0 ≤ α) (β0 : 0 ≤ β) (α1 : α' ≤ 0) (β1 : β' ≤ 0) (δ0 : 0 ≤ δ) (hm : α * normSq x + β * normSq y ≤ μ) (hd : -(α' * normSq x + β' * normSq y) ≤ δ / 2 * μ) :
    Quiet (net α β (α * normSq x + β * normSq y) f g) (net α' β' (α' * normSq x + β' * normSq y) f g) (W α β (2 * μ) f g) q (6 * μ) δ := by
  have m0 : 0 ≤ α * normSq x + β * normSq y := add_nonneg (mul_nonneg α0 (normSq_nonneg x)) (mul_nonneg β0 (normSq_nonneg y))
  have m10 : 0 ≤ -α' * normSq x + -β' * normSq y := add_nonneg (mul_nonneg (by linarith) (normSq_nonneg x)) (mul_nonneg (by linarith) (normSq_nonneg y))
  have H := h.empty
  have k' : -net α' β' (α' * normSq x + β' * normSq y) f g = energyOf (lower x y f g) (lower ((starRingEnd ℂ) x) ((starRingEnd ℂ) y) f g) (-(((-α' : ℝ) : ℂ) * x ^ 2 + ((-β' : ℝ) : ℂ) * y ^ 2)) (-α' * normSq x + -β' * normSq y) := by
    rw [← h.energy]; unfold net P; push_cast; module
  obtain ⟨b1, b2, b3, b4, b5⟩ := H.small m0 (turn_le α0 β0) (h.energy α β)
  have c5 := (H.small m10 (turn_le (neg_nonneg.mpr α1) (neg_nonneg.mpr β1)) k').2.2.2.2
  have step := (H.steps (-(((-α' : ℝ) : ℂ) * x ^ 2 + ((-β' : ℝ) : ℂ) * y ^ 2)) (-α' * normSq x + -β' * normSq y)).1
  rw [← k', neg_mul] at step
  refine gather (w := ((2 * μ + (α * normSq x + β * normSq y) : ℝ) : ℂ)) (A := ((-α' : ℝ) : ℂ) * x ^ 2 + ((-β' : ℝ) : ℂ) * y ^ 2) (m₁ := -α' * normSq x + -β' * normSq y) m0 hm δ0 (by linarith) h.asks ?_ ?_ ?_ b1 b2 b3 b4 H.size.1 ?_ b5 ?_
  · unfold net W; push_cast; module
  · rw [norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · rw [← norm_neg]; exact turn_le (neg_nonneg.mpr α1) (neg_nonneg.mpr β1)
  · rw [neg_smul] at step; exact neg_injective step
  · rw [mul_neg, neg_mul] at c5; exact neg_eq_zero.mp c5

#print axioms Ground.quiet
#print axioms Ground.empty
#print axioms Ground.energy
end Oscillator
