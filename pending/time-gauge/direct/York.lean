import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.LinearCombination

/- General relativity, cut into slices of constant expansion rate. The three constraints for the momentum are solved, and the last one is an equation for the local scale `φ` of space:

     `L φ = G(φ) - t φ⁵`,   `L = -8 Δ + R`.

   `R` is the curvature of a fixed reference metric. `G` is the energy of the waves' motion and of all matter, and `t` is the square of the expansion rate, without the part of empty space.
   Everything that waves do to each other directly is in this equation, at every order. -/
namespace York
open MeasureTheory

variable {M : Type*} [MeasurableSpace M]

/-- One universe at the volume `V`, and how it changes with the volume when the waves and the matter are held fixed. `u` is the rate of the scale `φ`, `r` the rate of `t`. -/
structure Slice (μ : Measure M) (L : (M → ℝ) → M → ℝ) (φ u : M → ℝ) (g g' : M → ℝ) (t r V : ℝ) : Prop where
  V0 : 0 < V
  pos : ∀ x, 0 < φ x
  /-- The constraint. -/
  eq : ∀ x, L φ x = g x - t * φ x ^ 5
  /-- Its rate. -/
  rate : ∀ x, L u x = g' x * u x - (r * φ x ^ 5 + t * (5 * φ x ^ 4 * u x))
  /-- The volume and its rate. -/
  vol : ∫ x, φ x ^ 6 ∂μ = V
  one : ∫ x, 6 * φ x ^ 5 * u x ∂μ = 1
  /-- The energy density of waves and matter falls at least like the inverse square of the length scale. -/
  thin : ∀ x, g' x * φ x ≤ g x
  /-- For `L = -8 Δ + R` the difference of the two sides is `8 ∫ φ² |∇(u/φ)|²`. -/
  green : ∫ x, L φ x / φ x * u x ^ 2 ∂μ ≤ ∫ x, u x * L u x ∂μ
  i₁ : Integrable (fun x => φ x ^ 6) μ
  i₂ : Integrable (fun x => φ x ^ 5 * u x) μ
  i₃ : Integrable (fun x => φ x ^ 4 * u x ^ 2) μ
  i₄ : Integrable (fun x => L φ x / φ x * u x ^ 2) μ
  i₅ : Integrable (fun x => u x * L u x) μ

omit [MeasurableSpace M] in
/-- The rate of the constraint follows from the constraint at all volumes, because `L` does not depend on the volume. -/
theorem rate_of {L : (M → ℝ) → M → ℝ} {Φ : ℝ → M → ℝ} {t : ℝ → ℝ} {G : ℝ → ℝ} {V r G' : ℝ} {u : M → ℝ} {x : M}
    (eq : ∀ᶠ v in nhds V, L (Φ v) x = G (Φ v x) - t v * Φ v x ^ 5) (dΦ : HasDerivAt (fun v => Φ v x) (u x) V) (dL : HasDerivAt (fun v => L (Φ v) x) (L u x) V)
    (dt : HasDerivAt t r V) (dG : HasDerivAt G G' (Φ V x)) : L u x = G' * u x - (r * Φ V x ^ 5 + t V * (5 * Φ V x ^ 4 * u x)) := by
  have h : HasDerivAt (fun v => G (Φ v x) - t v * Φ v x ^ 5) (G' * u x - (r * Φ V x ^ 5 + t V * (((5 : ℕ) : ℝ) * Φ V x ^ (5 - 1) * u x))) V := by
    have c : HasDerivAt (fun v => G (Φ v x)) (G' * u x) V := HasDerivAt.comp V (h₂ := G) dG dΦ
    exact c.sub (dt.mul (dΦ.pow 5))
  refine (dL.unique (HasDerivAt.congr_of_eventuallyEq h eq)).trans ?_
  norm_num

theorem Slice.sixth {μ : Measure M} {L : (M → ℝ) → M → ℝ} {φ u g g' : M → ℝ} {t r V : ℝ} (h : Slice μ L φ u g g' t r V) : ∫ x, φ x ^ 5 * u x ∂μ = 1 / 6 := by
  have : ∫ x, 6 * φ x ^ 5 * u x ∂μ = 6 * ∫ x, φ x ^ 5 * u x ∂μ := by rw [← integral_const_mul]; congr 1; funext x; ring
  linarith [h.one]

/-- **The whole energy thins out.** With every direct action of the waves on each other, the share of all waves and all matter falls at least like the power -2/3 of the volume.
    The assumption `wide` follows from `green` if `t` is not negative, see `thins`. On closed spaces such as a sphere the energy can be below zero. Then `wide` says that space has no long necks: the slowest wave on it, in the metric `φ⁴ h`, has at least half of the square frequency `|t|`. -/
theorem thins_closed {μ : Measure M} {L : (M → ℝ) → M → ℝ} {φ u g g' : M → ℝ} {t r V : ℝ} (h : Slice μ L φ u g g' t r V)
    (wide : ∫ x, L φ x / φ x * u x ^ 2 ∂μ + 4 * -t * (∫ x, φ x ^ 4 * u x ^ 2 ∂μ - 1 / 36 / V) ≤ ∫ x, u x * L u x ∂μ) : r ≤ -(2 / 3 / V) * t := by
  have V0 := h.V0
  have a5 := h.sixth
  have point : ∀ x, u x * L u x - L φ x / φ x * u x ^ 2 ≤ -r * (φ x ^ 5 * u x) - 4 * t * (φ x ^ 4 * u x ^ 2) := fun x => by
    have p := h.pos x
    have k : (g' x - g x / φ x) * u x ^ 2 ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      rw [sub_nonpos, le_div_iff₀ p]; exact h.thin x
    have e : L φ x / φ x = g x / φ x - t * φ x ^ 4 := by rw [h.eq x]; field_simp
    rw [h.rate x, e]
    nlinarith
  have total : ∫ x, (u x * L u x - L φ x / φ x * u x ^ 2) ∂μ ≤ ∫ x, (-r * (φ x ^ 5 * u x) - 4 * t * (φ x ^ 4 * u x ^ 2)) ∂μ :=
    integral_mono (h.i₅.sub h.i₄) ((h.i₂.const_mul _).sub (h.i₃.const_mul _)) point
  rw [integral_sub h.i₅ h.i₄, integral_sub (h.i₂.const_mul _) (h.i₃.const_mul _), integral_const_mul, integral_const_mul, a5] at total
  have e : -(2 / 3 / V) * t = -6 * (4 * t * (1 / 36 / V)) := by field_simp; ring
  rw [e]
  linarith

/-- The same without any assumption on the shape of space, if the energy is not negative. -/
theorem thins {μ : Measure M} {L : (M → ℝ) → M → ℝ} {φ u g g' : M → ℝ} {t r V : ℝ} (h : Slice μ L φ u g g' t r V) (t0 : 0 ≤ t) : r ≤ -(2 / 3 / V) * t := by
  have V0 := h.V0
  have a5 := h.sixth
  -- The mean of a square is at least the square of the mean.
  have big : 1 / 36 / V ≤ ∫ x, φ x ^ 4 * u x ^ 2 ∂μ := by
    set c := 1 / 6 / V with hc
    have nn : 0 ≤ ∫ x, φ x ^ 4 * (u x - c * φ x) ^ 2 ∂μ := integral_nonneg fun x => by have := h.pos x; positivity
    have e : (fun x => φ x ^ 4 * (u x - c * φ x) ^ 2) = fun x => φ x ^ 4 * u x ^ 2 - (2 * c * (φ x ^ 5 * u x) - c ^ 2 * φ x ^ 6) := by funext x; ring
    have j₂ : Integrable (fun x => 2 * c * (φ x ^ 5 * u x)) μ := h.i₂.const_mul _
    have j₁ : Integrable (fun x => c ^ 2 * φ x ^ 6) μ := h.i₁.const_mul _
    have j : Integrable (fun x => 2 * c * (φ x ^ 5 * u x) - c ^ 2 * φ x ^ 6) μ := j₂.sub j₁
    rw [e, integral_sub h.i₃ j, integral_sub j₂ j₁, integral_const_mul, integral_const_mul, a5, h.vol] at nn
    have : 2 * c * (1 / 6) - c ^ 2 * V = 1 / 36 / V := by rw [hc]; field_simp; norm_num
    linarith
  refine thins_closed h ?_
  have := mul_nonneg t0 (sub_nonneg.mpr big)
  linarith [h.green]

omit [MeasurableSpace M] in
/-- **The whole energy is never negative** on a space that has no metric of positive scalar curvature, such as a torus. The last assumption is that property. It is a theorem by Schoen and Yau and by Gromov and Lawson. -/
theorem never_negative [Nonempty M] {L : (M → ℝ) → M → ℝ} {φ g : M → ℝ} {t : ℝ} (pos : ∀ x, 0 < φ x) (eq : ∀ x, L φ x = g x - t * φ x ^ 5) (g0 : ∀ x, 0 ≤ g x)
    (none : ∀ φ : M → ℝ, (∀ x, 0 < φ x) → (∀ x, 0 ≤ L φ x) → ∀ x, L φ x = 0) : 0 ≤ t ∧ (t = 0 → ∀ x, g x = 0 ∧ L φ x = 0) := by
  have key : t ≤ 0 → ∀ x, g x - t * φ x ^ 5 = 0 := fun h x => by
    rw [← eq]
    refine none φ pos (fun y => ?_) x
    rw [eq]
    have := pow_pos (pos y) 5
    nlinarith [g0 y]
  constructor
  · by_contra c
    push_neg at c
    obtain ⟨x⟩ := ‹Nonempty M›
    have := key c.le x
    have := pow_pos (pos x) 5
    nlinarith [g0 x]
  · intro e x
    have := key e.le x
    rw [e, zero_mul, sub_zero] at this
    exact ⟨this, by rw [eq, e, this]; ring⟩

/-- Which energies thin out fast enough: every power of the length scale from -2 on, such as curvature (-2), dust (-3), radiation (-4) and the motion of waves and fields (-6). In terms of `φ` these are the powers 1, -1, -3 and -7. -/
theorem power_thin {c φ : ℝ} (n : ℕ) (c0 : 0 ≤ c) (hφ : 0 < φ) : (-(n : ℝ) * c * (φ ^ (n + 1))⁻¹) * φ ≤ c * (φ ^ n)⁻¹ := by
  have e : (-(n : ℝ) * c * (φ ^ (n + 1))⁻¹) * φ = -(n : ℝ) * (c * (φ ^ n)⁻¹) := by rw [pow_succ]; field_simp
  rw [e]
  have : 0 ≤ c * (φ ^ n)⁻¹ := by positivity
  have : 0 ≤ (n : ℝ) * (c * (φ ^ n)⁻¹) := by positivity
  linarith

end York

#print axioms York.rate_of
#print axioms York.thins
#print axioms York.never_negative
#print axioms York.power_thin
#print axioms York.thins_closed
