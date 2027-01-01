import Stretched

/- One constraint at every point. In general relativity there is not one energy that has to be zero, but one at every point of space. One may let the clocks at the point `p` run at the rate `N p`, for any function `N`, the lapse. Each choice has its own motion of the states, and the state of the universe must not change under any of them. And there are the symmetries that move the points of space. They carry the constraint with the lapse `N` to the one with the lapse that has been moved along.
   This is all that is used here. Nothing is said about the matter, the interactions, the number of points, or what the energies are.
   The lapse may be a number at each point, or it may count per volume. In the second case it also picks up a factor when the flow makes the volume at a point larger. The factor is `w`. -/
namespace Everywhere
open Typical Bare Beats Filter Stretched
open scoped InnerProductSpace Topology

variable {M : Type*} {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- **The constraints at all points.** `C N` is the motion that belongs to the lapse `N`. If all clocks run `c` times as fast, the same happens in the `c`th part of the time. The lapses that are allowed are the ones in `L`. -/
structure Constraints (L : Set (M → ℝ)) (C : (M → ℝ) → ℝ → J →ₗᵢ[ℂ] J) : Prop where
  motion : ∀ N ∈ L, Motion (C N)
  faster : ∀ N ∈ L, ∀ c : ℝ, 0 < c → ∀ s, C (fun p => c * N p) s = C N (c * s)

/-- **A flow of space** `φ`, and what it does to the states. It carries the constraint with one lapse to the constraint with the lapse that has been moved along. The factor `w` is `1` when the lapse is a number at each point. -/
structure Flow (L : Set (M → ℝ)) (C : (M → ℝ) → ℝ → J →ₗᵢ[ℂ] J) (φ : ℝ → M → M) (w : ℝ → M → ℝ) (U : ℝ → J →ₗᵢ[ℂ] J) : Prop where
  motion : Motion U
  carry : ∀ N ∈ L, ∀ t s x, U t (C N s x) = C (fun p => w t p * N (φ (-t) p)) s (U t x)

variable {L : Set (M → ℝ)} {C : (M → ℝ) → ℝ → J →ₗᵢ[ℂ] J} {φ : ℝ → M → M} {w : ℝ → M → ℝ} {U : ℝ → J →ₗᵢ[ℂ] J}

/-- The flow multiplies the lapse `N` by a number that depends on the time only. -/
def Scales (φ : ℝ → M → M) (w : ℝ → M → ℝ) (N : M → ℝ) (l : ℝ) : Prop := ∀ t p, w t p * N (φ (-t) p) = Real.exp (l * t) * N p

/-- If the flow multiplies the lapse by a number, it stretches the motion that belongs to it. -/
theorem stretches (c : Constraints L C) (f : Flow L C φ w U) {N : M → ℝ} (hN : N ∈ L) {l : ℝ} (l0 : l ≠ 0) (h : Scales φ w N l) : Stretches U (C N) l where
  first := f.motion
  second := c.motion N hN
  rate := l0
  stretch t s x := by
    rw [f.carry N hN, show (fun p => w t p * N (φ (-t) p)) = fun p => Real.exp (l * t) * N p from funext (h t), c.faster N hN _ (Real.exp_pos _)]

/-- **Time from every such constraint.** Let a flow of space multiply the lapse by a number that depends on the time only, and let the constraint change at least one state. Then there are states that satisfy this constraint, and in each of them almost all questions tell time and law, for ever, and they tell one time. -/
theorem time [CompleteSpace J] (c : Constraints L C) (f : Flow L C φ w U) {N : M → ℝ} (hN : N ∈ L) {l : ℝ} (l0 : l ≠ 0) (h : Scales φ w N l) (moves : ∃ a z, C N a z ≠ z) :
    (∃ ψ : Generate.Dom (C N) →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (Solved.move (C N) (c.motion N hN).add t x) = ψ x) ∧ Clocks (C N) (c.motion N hN) :=
  Stretched.time (stretches c f hN l0 h) moves

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] {ι : D →ₗᵢ[ℂ] J}

/-- **All constraints at once, and one time for each way to slice.** Let the state of the universe `ψ` satisfy the constraints at all points: it does not change under the motion of any lapse. Take any finite number of lapses, each of which is multiplied by a number under some flow of space, not always the same.
    Then almost all questions tell time and law for ever in every one of these ways to slice, and any two of them share one time in each. -/
theorem slicings (c : Constraints L C) (dense : DenseRange ι) {m : (M → ℝ) → ℝ → D → D} {H : (M → ℝ) → D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} (all : ∀ N ∈ L, World (C N) ι (m N) (H N) ψ) (state : Decided.State ψ)
    {B : Type*} [Fintype B] {N : B → M → ℝ} (hN : ∀ b, N b ∈ L) {φ : B → ℝ → M → M} {w : B → ℝ → M → ℝ} {U : B → ℝ → J →ₗᵢ[ℂ] J} (f : ∀ b, Flow L C (φ b) (w b) (U b)) {l : B → ℝ} (l0 : ∀ b, l b ≠ 0) (h : ∀ b, Scales (φ b) (w b) (N b) (l b)) (moves : ∀ b, ∃ a z, C (N b) a z ≠ z)
    {S : Type*} [Fintype S] (k : S → ℕ) :
    Chance.Sure {q : ∀ s, Fin (k s + 2) → D | ∀ b, (∀ s, Tells (C (N b)) ι ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime (C (N b)) ι (q s) (q s')} := by
  refine Chance.several (fun b => all (N b) (hN b)) dense (fun _ => state) (fun b => ?_) k
  have w := all (N b) (hN b)
  -- A change of a state on which the energy operators are defined.
  obtain ⟨a, d, hd⟩ : ∃ (a : ℝ) (d : D), C (N b) a (ι d) ≠ ι d := by
    obtain ⟨a, z, hz⟩ := moves b
    by_contra n
    push_neg at n
    exact hz (dense.induction_on (p := fun z => C (N b) a z = z) z (isClosed_eq (C (N b) a).continuous continuous_id) (n a))
  have e : ι (m (N b) a d - d) = C (N b) a (ι d) - ι d := by rw [map_sub, w.stays]
  exact ⟨m (N b) a d - d, away (stretches c (f b) (hN b) (l0 b) (h b)) (fun q => hd (sub_eq_zero.mp (by rw [← e, q, map_zero]))) e⟩

/-! ### Which lapses does a flow of space multiply by a number? -/

section infinite
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distance from a point, or any power of it, when space is stretched from this point. -/
theorem distance (n : ℕ) : Scales (fun t (p : E) => Real.exp t • p) (fun _ _ => 1) (fun p => ‖p‖ ^ n) (-n) := fun t p => by
  show 1 * ‖Real.exp (-t) • p‖ ^ n = _
  rw [one_mul, norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_pow, ← Real.exp_nat_mul]; congr 2; ring

/-- The distance from a plane, with a sign. This is the time of all who are at rest beside a horizon, each with a constant acceleration. -/
theorem plane (e : E →ₗ[ℝ] ℝ) : Scales (fun t (p : E) => Real.exp t • p) (fun _ _ => 1) e (-1) := fun t p => by
  show 1 * e (Real.exp (-t) • p) = _
  rw [one_mul, map_smul, smul_eq_mul, neg_one_mul]

/-- A lapse that is nowhere zero: it grows evenly in one direction, and the flow shifts space in this direction. -/
theorem slope (e : E →ₗ[ℝ] ℝ) (v : E) : Scales (fun t (p : E) => p + t • v) (fun _ _ => 1) (fun p => Real.exp (e p)) (-e v) := fun t p => by
  show 1 * Real.exp (e (p + -t • v)) = _
  rw [one_mul, map_add, map_smul, smul_eq_mul, Real.exp_add, mul_comm]; congr 2; ring

end infinite

/-- **No bounded lapse.** If the lapse is a number at each point, and there is a limit it does not exceed, then no flow multiplies it by a number, unless it is zero everywhere. In a closed universe every such lapse has a largest value. So the theorem says nothing about these, as it has to: with them a closed universe may have separate levels of energy, and then it comes back. -/
theorem unbounded {N : M → ℝ} {l : ℝ} (l0 : l ≠ 0) (h : Scales φ (fun _ _ => 1) N l) {B : ℝ} (hB : ∀ p, |N p| ≤ B) : ∀ p, N p = 0 := by
  by_contra n
  push_neg at n
  obtain ⟨p, hp⟩ := n
  have a : ∀ t, Real.exp (l * t) * |N p| ≤ B := fun t => by
    have := h t p
    rw [← Real.abs_exp (l * t), ← abs_mul, ← this, one_mul]; exact hB _
  have q := a (B / |N p| / l)
  rw [mul_div_cancel₀ _ l0] at q
  have : B / |N p| + 1 ≤ Real.exp (B / |N p|) := Real.add_one_le_exp _
  have pos := abs_pos.mpr hp
  have : (B / |N p| + 1) * |N p| ≤ B := (mul_le_mul_of_nonneg_right this pos.le).trans q
  rw [add_mul, div_mul_cancel₀ _ pos.ne'] at this
  linarith

open MeasureTheory in
/-- **Somewhere the clocks have to stand still.** Let the lapse count per volume, and let `w` be the change of the volumes under the flow. If the lapse is positive everywhere, and the sum of `1 / N` over all of space is finite, as it is for a lapse without zeros in a closed universe, then no flow multiplies it by a number. -/
theorem positive [MeasurableSpace M] {μ : Measure M} (μ0 : μ ≠ 0) (change : ∀ t (g : M → ℝ), ∫ p, (w t p)⁻¹ * g (φ (-t) p) ∂μ = ∫ p, g p ∂μ) {N : M → ℝ} (pos : ∀ p, 0 < N p) (fin : Integrable (fun p => (N p)⁻¹) μ) {l : ℝ} (l0 : l ≠ 0) : ¬Scales φ w N l := fun h => by
  have e := change (1 / l) fun p => (N p)⁻¹
  simp only [← mul_inv, h (1 / l), mul_one_div_cancel l0] at e
  simp only [mul_inv] at e
  rw [integral_const_mul] at e
  have z : ∫ p, (N p)⁻¹ ∂μ = 0 := by
    have : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_le_exp (1 : ℝ)])
    by_contra q
    exact this.ne (mul_right_cancel₀ q (e.trans (one_mul _).symm))
  have := (integral_eq_zero_iff_of_nonneg (fun p => (inv_pos.mpr (pos p)).le) fin).mp z
  refine μ0 (Measure.measure_univ_eq_zero.mp (measure_mono_null (fun p _ => ?_) (ae_iff.mp this)))
  exact (inv_pos.mpr (pos p)).ne'

section closed
variable {E : Type*} [NormedAddCommGroup E]

/-- A closed space without an edge: the sphere. `p.1` is the height, between `-1` and `1`, and `p.2` is the rest. -/
def Ball (E : Type*) [NormedAddCommGroup E] : Type _ := {p : ℝ × E // p.1 ^ 2 + ‖p.2‖ ^ 2 = 1}

theorem height (p : Ball E) : -1 ≤ p.1.1 ∧ p.1.1 ≤ 1 := by
  have := p.2; constructor <;> nlinarith [sq_nonneg ‖p.1.2‖]

/-- How much smaller the lengths near the point `p` become under the flow for the time `t`. -/
noncomputable def shrink (t : ℝ) (p : Ball E) : ℝ := Real.cosh t + p.1.1 * Real.sinh t

theorem shrink_pos (t : ℝ) (p : Ball E) : 0 < shrink t p := by
  obtain ⟨a, b⟩ := height p
  have c := Real.exp_pos t
  have d := Real.exp_pos (-t)
  unfold shrink
  rw [Real.cosh_eq, Real.sinh_eq]
  rcases eq_or_lt_of_le b with e | e
  · rw [e]; linarith
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + p.1.1) c.le, mul_pos (by linarith : (0 : ℝ) < 1 - p.1.1) d]

variable [NormedSpace ℝ E]

/-- **A flow of the sphere.** All points move away from the lowest one and towards the highest one. Angles stay the same, and lengths near a point are divided by `shrink`. -/
noncomputable def rise (t : ℝ) (p : Ball E) : Ball E :=
  ⟨((p.1.1 * Real.cosh t + Real.sinh t) / shrink t p, (shrink t p)⁻¹ • p.1.2), by
    have s := shrink_pos t p
    have e := p.2
    have c := Real.cosh_sq t
    show ((p.1.1 * Real.cosh t + Real.sinh t) / shrink t p) ^ 2 + ‖(shrink t p)⁻¹ • p.1.2‖ ^ 2 = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr s), div_pow, mul_pow, inv_pow, inv_mul_eq_div, ← add_div, div_eq_one_iff_eq (by positivity)]
    unfold shrink
    linear_combination e + (p.1.1 ^ 2 - 1) * c⟩

theorem rise_zero (p : Ball E) : rise 0 p = p := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;> simp [rise, shrink]

theorem shrink_add (s t : ℝ) (p : Ball E) : shrink (s + t) p = shrink s (rise t p) * shrink t p := by
  have q := (shrink_pos t p).ne'
  show _ = (Real.cosh s + (p.1.1 * Real.cosh t + Real.sinh t) / shrink t p * Real.sinh s) * shrink t p
  rw [add_mul, mul_right_comm, div_mul_cancel₀ _ q]
  unfold shrink
  rw [Real.cosh_add, Real.sinh_add]; ring

/-- It is a flow: the time `t` and then the time `s` make the time `s + t`. -/
theorem rise_add (s t : ℝ) (p : Ball E) : rise (s + t) p = rise s (rise t p) := by
  have q := (shrink_pos t p).ne'
  have q' := (shrink_pos s (rise t p)).ne'
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show (p.1.1 * Real.cosh (s + t) + Real.sinh (s + t)) / shrink (s + t) p = ((p.1.1 * Real.cosh t + Real.sinh t) / shrink t p * Real.cosh s + Real.sinh s) / shrink s (rise t p)
    rw [shrink_add, div_eq_div_iff (mul_ne_zero q' q) q', Real.cosh_add, Real.sinh_add]
    field_simp
    unfold shrink; ring
  · show (shrink (s + t) p)⁻¹ • p.1.2 = (shrink s (rise t p))⁻¹ • (shrink t p)⁻¹ • p.1.2
    rw [smul_smul, shrink_add, mul_inv]

/-- **A closed universe.** Let the lapse count per volume, and let space be a sphere with `n` dimensions. Take the lapse `(1 - height) ^ n`. It is positive at all points but the highest one. The flow of the sphere multiplies it by a number, when the change of the volumes, the `n`th power of `shrink`, is taken into account.
    So the theorems hold for a closed universe with any matter, for clocks that count steps in proportion to the volume at their place. -/
theorem sphere (n : ℕ) : Scales (rise (E := E)) (fun t p => shrink (-t) p ^ n) (fun p => (1 - p.1.1) ^ n) n := fun t p => by
  have s := shrink_pos (-t) p
  show shrink (-t) p ^ n * (1 - (p.1.1 * Real.cosh (-t) + Real.sinh (-t)) / shrink (-t) p) ^ n = _
  rw [← mul_pow, mul_sub, mul_div_cancel₀ _ s.ne', Real.exp_nat_mul, ← mul_pow]
  congr 1
  unfold shrink
  rw [Real.cosh_neg, Real.sinh_neg, ← Real.cosh_add_sinh]; ring

omit [NormedSpace ℝ E] in
theorem sphere_pos (n : ℕ) (p : Ball E) (top : p.1.2 ≠ 0 ∨ p.1.1 ≠ 1) : 0 < (1 - p.1.1) ^ n := by
  refine pow_pos (sub_pos.mpr (lt_of_le_of_ne (height p).2 fun e => ?_)) n
  rcases top with h | h
  · have := p.2; rw [e] at this; exact h (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith)))
  · exact h e

end closed

#print axioms time
#print axioms slicings
#print axioms unbounded
#print axioms positive
#print axioms distance
#print axioms plane
#print axioms slope
#print axioms rise_add
#print axioms sphere
end Everywhere
