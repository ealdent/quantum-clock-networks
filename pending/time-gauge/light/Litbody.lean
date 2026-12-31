import Answered

/- **A body in light changes along the course of the light, and the bound does not contain the number of the waves.** `Lit` collects what is known: the matter follows the light (`Courses.Course`), the body has the bounded energy `h`, and three numbers bound the light. `K ^ 2` bounds the mean square of the field. `A ^ 2` bounds the mean square of the force added up over the time `T`. `L` bounds how fast the force changes during the short time `s`. None of them grows with the number of the waves. `Hardly μ τ x T y` says that the state of the body changes on the average by at most `y` at each time up to `T`. Then the light acts on the body with at most the strength of `capped_small`, and this is small if `y`, `1 / T` and the rest `g` are small. There the field counts only up to the size one, and the bound has no root (`capped_plain` writes it out). `light_small` counts the whole field once, and `force_small` is for the mean square of the force, with one more bound for the fourth power of the field. These two bounds have a root. So a body on which the light acts more strongly must change. -/
namespace Litbody
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open Standstill (acts)
open Stirring
open Courses Meanbound Bodycourse Drifting Calmbody Answered

variable {Ω : Type*} [MeasurableSpace Ω] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The state of the body hardly changes.** At each time `u` up to `T`, the mean over all courses of the change `gone τ x u` is at most `y`. -/
def Hardly (μ : Measure Ω) (τ : ℝ → Ω → Ω) (x : Ω → W) (T y : ℝ) : Prop := ∀ u, 0 ≤ u → u ≤ T → Atmost μ (gone τ x u) y

/-- **A body in light.**
* `course`: the matter follows the light, up to a rest of the size `g`.
* `law`, `self`: the body alone has the bounded energy `h`.
* `seen`: the force of the light `z` is at most `d` times the size `n z` of its field, and `K ^ 2` bounds the mean square of the field at each time up to `T`.
* `inD`: every force of the light is in the set `D`.
* `potential`: `Φ` is the force added up over the time, and `A ^ 2` bounds the mean square of this sum over the time `T`.
* `turns`: during the short time `s` the force changes at most at the rate `L`, in the mean square. -/
structure Lit (μ : Measure Ω) (τ : ℝ → Ω → Ω) (R : ℝ → W ≃ₗᵢ[ℂ] W) (F : Ω → W →L[ℂ] W) (x r : Ω → W) (E g : ℝ) (h : W →L[ℂ] W) (D : Submodule ℝ (W →L[ℂ] W)) (n : Ω → ℝ) (d K A L T s : ℝ) : Prop where
  course : Course μ τ R F x r E g
  law : Law R h
  self : adjoint h = h
  seen : Seen μ τ F x r n d K T
  inD : ∀ z, F z ∈ D
  g0 : 0 ≤ g
  A0 : 0 ≤ A
  potential : ∃ Φ : ℝ → Ω → W →L[ℂ] W, (∀ z u, HasDerivAt (fun u => Φ u z) (F (τ u z)) u) ∧ StronglyMeasurable (fun z => Φ T z - Φ 0 z) ∧ Atmost μ (fun z => ‖Φ T z - Φ 0 z‖ ^ 2 * ‖x z‖ ^ 2) (A ^ 2)
  L0 : 0 ≤ L
  s0 : 0 < s
  sT : s ≤ T
  turns : ∀ u, 0 ≤ u → u ≤ s → Atmost μ (fun z => ‖F (τ u z) - F z‖ ^ 2 * ‖x z‖ ^ 2) ((L * u) ^ 2)

/-- The bound for the mean of the commutator of the state with the energy. -/
noncomputable def byenergy (hn d K A T y g : ℝ) : ℝ := rate hn d K y g + (y + 2 * A) / T

/-- The bound for the mean of the commutator of the state with the energy and the force. -/
noncomputable def byforce (hn d K L s y g : ℝ) : ℝ := rate hn d K y g + 2 * (L * s) + y / s

/-- The bound for the strength of the light, counted once in the field. -/
noncomputable def first (hn K c e a b : ℝ) : ℝ := e * K + (√(2 * hn * K ^ 2) * √a + a + b) / c

/-- The bound for the mean square of the force. -/
noncomputable def second (hn d K M c e a b : ℝ) : ℝ := e * K ^ 2 + (√(2 * hn * M) * √a + √(2 * hn * K ^ 2) * √a + √(2 * hn * K ^ 2 + 2 * d * (K * √M)) * √b) / c

/-- The bound for the strength of the light with the field capped at the size one. -/
noncomputable def capped (c e a b : ℝ) : ℝ := e + (2 * a + b) / c

variable {μ : Measure Ω} {τ : ℝ → Ω → Ω} {R : ℝ → W ≃ₗᵢ[ℂ] W} {F : Ω → W →L[ℂ] W} {x r : Ω → W} {E g : ℝ} {h : W →L[ℂ] W} {D : Submodule ℝ (W →L[ℂ] W)} {n : Ω → ℝ} {d K A L T s y c e : ℝ}

/-- A shorter time `s` is allowed. -/
theorem Lit.shorter (lit : Lit μ τ R F x r E g h D n d K A L T s) {s' : ℝ} (s0 : 0 < s') (le : s' ≤ s) : Lit μ τ R F x r E g h D n d K A L T s' :=
  { lit with s0 := s0, sT := le.trans lit.sT, turns := fun u u0 us => lit.turns u u0 (us.trans le) }

theorem byenergy_pos {hn : ℝ} (hn0 : 0 ≤ hn) (d0 : 0 ≤ d) (K0 : 0 ≤ K) (A0 : 0 ≤ A) (T0 : 0 < T) (y0 : 0 ≤ y) (g0 : 0 ≤ g) : 0 ≤ byenergy hn d K A T y g :=
  add_nonneg (rate_pos hn0 d0 K0 y0 g0) (by positivity)

theorem byforce_pos {hn : ℝ} (hn0 : 0 ≤ hn) (d0 : 0 ≤ d) (K0 : 0 ≤ K) (L0 : 0 ≤ L) (s0 : 0 < s) (y0 : 0 ≤ y) (g0 : 0 ≤ g) : 0 ≤ byforce hn d K L s y g :=
  add_nonneg (add_nonneg (rate_pos hn0 d0 K0 y0 g0) (by positivity)) (by positivity)

/-- The mean square of the field in the state itself. -/
theorem Lit.field (lit : Lit μ τ R F x r E g h D n d K A L T s) : Atmost μ (fun z => n z ^ 2 * ‖x z‖ ^ 2) (K ^ 2) := by
  have k := lit.seen.field 0 le_rfl (lit.s0.le.trans lit.sT)
  simpa only [lit.course.start] using k

/-- **The state nearly commutes with the energy.** -/
theorem Lit.energy [SFinite μ] (lit : Lit μ τ R F x r E g h D n d K A L T s) (y0 : 0 ≤ y) (still : Hardly μ τ x T y) : Atmost μ (fun z => ‖acts h (own (x z))‖) (byenergy ‖h‖ d K A T y g) := by
  obtain ⟨Φ, hΦ, mΦ, bΦ⟩ := lit.potential
  exact calm_energy lit.course lit.law lit.self lit.seen lit.g0 y0 still hΦ mΦ lit.A0 bΦ (lit.s0.trans_le lit.sT)

/-- **The state nearly commutes with the energy plus the force.** -/
theorem Lit.force [SFinite μ] (lit : Lit μ τ R F x r E g h D n d K A L T s) (y0 : 0 ≤ y) (still : Hardly μ τ x T y) : Atmost μ (fun z => ‖acts (h + F z) (own (x z))‖) (byforce ‖h‖ d K L s y g) :=
  calm_force lit.course lit.law lit.self lit.seen lit.g0 y0 still lit.L0 lit.s0 lit.sT lit.turns

/-- **If the body hardly changes, the light hardly acts on it.** The body answers to the forces of `D` (`Stirring.Answer`, with the numbers `c` and `e`). `(n z)⁻¹ ^ 2 * ‖F z (x z)‖ ^ 2` is the square of what a field of the size one does to the state of the body, with the weight of the body. It counts with the factor `min 1 (n z)`: fully if the field has at least the size one, and in proportion to the field below. Its mean is at most `capped`: this is `e` plus `(2 a + b) / c`, where `a` and `b` are sums of multiples of `y`, `√y`, `g`, `1 / T`, `s` and `y / s`. -/
theorem capped_small [SFinite μ] (lit : Lit μ τ R F x r E g h D n d K A L T s) (ans : Answer h D d c e) (c0 : 0 < c) (e0 : 0 ≤ e) (y0 : 0 ≤ y) (still : Hardly μ τ x T y) :
    Atmost μ (fun z => min 1 (n z) * ((n z)⁻¹ ^ 2 * ‖F z (x z)‖ ^ 2)) (capped c e (byenergy ‖h‖ d K A T y g) (byforce ‖h‖ d K L s y g)) :=
  capped_le lit.seen.state lit.seen.pos lit.seen.force lit.inD ans c0 e0 (weight lit.course)
    (byenergy_pos (norm_nonneg h) lit.seen.d0 lit.seen.K0 lit.A0 (lit.s0.trans_le lit.sT) y0 lit.g0) (lit.energy y0 still)
    (byforce_pos (norm_nonneg h) lit.seen.d0 lit.seen.K0 lit.L0 lit.s0 y0 lit.g0) (lit.force y0 still)

/-- **The same in plain numbers.** The short time is `√y`, and `y ≤ 1`. Then the strength is at most `e` plus a fixed number times `√y`, plus fixed numbers times `g` and `1 / T`, all divided by `c`. The fixed numbers contain only the size of the energy, the reach `d` of the body and the bounds `K`, `A`, `L` for the light. -/
theorem capped_plain [SFinite μ] (lit : Lit μ τ R F x r E g h D n d K A L T (√y)) (ans : Answer h D d c e) (c0 : 0 < c) (e0 : 0 ≤ e) (y1 : y ≤ 1) (still : Hardly μ τ x T y) :
    Atmost μ (fun z => min 1 (n z) * ((n z)⁻¹ ^ 2 * ‖F z (x z)‖ ^ 2)) (e + ((6 * ‖h‖ + 6 * d * (√2 * K) + 2 * L + 1) * √y + 6 * g + 2 * ((1 + 2 * A) / T)) / c) := by
  have w0 : 0 < √y := lit.s0
  have y0 : 0 < y := Real.sqrt_pos.mp w0
  have T0 : 0 < T := w0.trans_le lit.sT
  have hn0 := norm_nonneg h
  have ww : √y * √y = y := Real.mul_self_sqrt y0.le
  have w1 : √y ≤ 1 := Real.sqrt_le_one.mpr y1
  have yw : y ≤ √y := by nlinarith
  have e1 : y / √y = √y := by rw [div_eq_iff w0.ne', ww]
  have e2 : (y + 2 * A) / T ≤ (1 + 2 * A) / T := div_le_div_of_nonneg_right (by linarith) T0.le
  have hy : ‖h‖ * y ≤ ‖h‖ * √y := mul_le_mul_of_nonneg_left yw hn0
  refine (capped_small lit ans c0 e0 y0.le still).weaken ?_
  unfold capped byenergy byforce rate
  rw [e1]
  have k : 2 * (2 * ‖h‖ * y + 2 * d * (√2 * K * √y) + 2 * g + (y + 2 * A) / T) + (2 * ‖h‖ * y + 2 * d * (√2 * K * √y) + 2 * g + 2 * (L * √y) + √y) ≤ (6 * ‖h‖ + 6 * d * (√2 * K) + 2 * L + 1) * √y + 6 * g + 2 * ((1 + 2 * A) / T) := by
    have e3 : (6 * ‖h‖ + 6 * d * (√2 * K) + 2 * L + 1) * √y = 6 * (‖h‖ * √y) + 6 * d * (√2 * K * √y) + 2 * (L * √y) + √y := by ring
    rw [e3]
    linarith
  have k' := div_le_div_of_nonneg_right k c0.le
  linarith

/-- **The same with the whole field counted once.** `(n z)⁻¹ * ‖F z (x z)‖ ^ 2` is the size of the field times the square of what a field of the size one does to the state of the body. Its mean is at most `first`: this is `e * K` plus terms that are small if `y`, `1 / T`, `g` and `s` are small. -/
theorem light_small [SFinite μ] (lit : Lit μ τ R F x r E g h D n d K A L T s) (ans : Answer h D d c e) (c0 : 0 < c) (e0 : 0 ≤ e) (y0 : 0 ≤ y) (still : Hardly μ τ x T y) :
    Atmost μ (fun z => (n z)⁻¹ * ‖F z (x z)‖ ^ 2) (first ‖h‖ K c e (byenergy ‖h‖ d K A T y g) (byforce ‖h‖ d K L s y g)) :=
  strength_le lit.seen.state lit.seen.size lit.seen.pos lit.seen.force lit.inD ans c0 e0 (weight lit.course) lit.seen.K0 lit.field
    (byenergy_pos (norm_nonneg h) lit.seen.d0 lit.seen.K0 lit.A0 (lit.s0.trans_le lit.sT) y0 lit.g0) (lit.energy y0 still)
    (byforce_pos (norm_nonneg h) lit.seen.d0 lit.seen.K0 lit.L0 lit.s0 y0 lit.g0) (lit.force y0 still)

/-- **The same for the mean square of the force.** `M` bounds the mean of the fourth power of the field. The mean of `‖F z (x z)‖ ^ 2` is at most `second`: this is `e * K ^ 2` plus terms that are small if `y`, `1 / T`, `g` and `s` are small. -/
theorem force_small [SFinite μ] {M : ℝ} (lit : Lit μ τ R F x r E g h D n d K A L T s) (ans : Answer h D d c e) (c0 : 0 < c) (e0 : 0 ≤ e) (quart : Atmost μ (fun z => n z ^ 4 * ‖x z‖ ^ 2) M) (y0 : 0 ≤ y) (still : Hardly μ τ x T y) :
    Atmost μ (fun z => ‖F z (x z)‖ ^ 2) (second ‖h‖ d K M c e (byenergy ‖h‖ d K A T y g) (byforce ‖h‖ d K L s y g)) :=
  force_le lit.seen.state lit.seen.forces lit.seen.size lit.seen.pos lit.seen.d0 lit.seen.force lit.inD ans c0 e0 lit.seen.K0 lit.field quart (lit.energy y0 still) (lit.force y0 still)

#print axioms Lit.shorter
#print axioms byenergy_pos
#print axioms byforce_pos
#print axioms Lit.field
#print axioms Lit.energy
#print axioms Lit.force
#print axioms capped_small
#print axioms capped_plain
#print axioms light_small
#print axioms force_small
end Litbody
