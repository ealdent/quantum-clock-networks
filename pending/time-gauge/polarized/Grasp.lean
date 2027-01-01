import Observe
import Averages
import Haze

/- **Which averages are operators.** The line of integration is moved up by an amount `σ` of more than half a unit. So every weight that is smooth up to this height, and small far away, gives an operator. -/
namespace Grasp
open Swaps Mirror Weave Entries Relations Conjugate Shift Symmetric Glide Evolve Faithful Metric Meek Window Observe Averages Haze
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

/-- The strip between the real instants and those moved up by `σ`. -/
def band (σ : ℝ) : Set ℂ := {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ σ}

theorem band_calm (a b c : Bool) {σ : ℝ} {k m : Ahead} (hk : 1 / 2 < k.1.re) (hm : 1 / 2 + σ < m.1.re) (s t : Acts) : Calm (band σ) (shared a b c k m s t) := by
  have hk' : k.bar.1.re = k.1.re := Complex.conj_re _
  have l := (Tied.const (V := band σ) (bar facing s)).wipe (y := fun ζ => -(ζ * Complex.I) + k.bar.1) (by fun_prop) (fun ζ h => by
    have := h.1
    simp [hk']
    linarith) a c
  have r := (Tied.const (V := band σ) t).wipe (y := fun ζ => ζ * Complex.I + m.1) (by fun_prop) (fun ζ h => by
    have := h.2
    simp
    linarith) b c
  exact l.pair (r.map (shift ⟨m.1 + k.bar.1, by rw [Complex.add_re]; linarith [m.2, k.bar.2]⟩)) meet

variable {σ : ℝ}

/-- The point at the distance `σ`, at the instant `w`. -/
def aside (hs : 1 / 2 < σ) (w : ℝ) : Right := ⟨σ - w * Complex.I, by simpa using hs⟩

theorem back_far (m : Ahead) (hm : 1 / 2 + σ < m.1.re) (w : ℝ) : 1 / 2 < (w * Complex.I - σ + m.1).re := by
  simp
  linarith

/-- The state that the metric makes, `σ` higher. -/
noncomputable def risen (hs : 1 / 2 < σ) (a b c : Bool) (m : Ahead) (hm : 1 / 2 + σ < m.1.re) (t : Acts) (w : ℝ) : State := entry a c (aside hs w) (move m (lower b c ⟨w * Complex.I - σ + m.1, back_far m hm w⟩ (state t)))

/-- The same state, with its length. -/
noncomputable def lifted (hs : 1 / 2 < σ) (a b c : Bool) (m : Ahead) (hm : 1 / 2 + σ < m.1.re) (t : Acts) (w : ℝ) : Waves := risen hs a b c m hm t w

/-- **So much higher it is the overlap with an honest state.** -/
theorem shared_lift (hs : 1 / 2 < σ) (a b c : Bool) (k m : Ahead) (hm : 1 / 2 + σ < m.1.re) (s t : Acts) (w : ℝ) : shared a b c k m s t (w + σ * Complex.I) = product (back (move k (state s))) (risen hs a b c m hm t w) := by
  have e1 : -(((w : ℂ) + σ * Complex.I) * Complex.I) + k.bar.1 = (shifted k.bar (aside hs w)).1 := by
    show _ = σ - (w : ℂ) * Complex.I + k.bar.1
    rw [add_mul, mul_assoc, Complex.I_mul_I]
    ring
  have e2 : ((w : ℂ) + σ * Complex.I) * Complex.I + m.1 = w * Complex.I - σ + m.1 := by
    rw [add_mul, mul_assoc, Complex.I_mul_I]
    ring
  have e : shared a b c k m s t (w + σ * Complex.I) = product (lower a c (shifted k.bar (aside hs w)) (back (state s))) (move ⟨m.1 + k.bar.1, by rw [Complex.add_re]; linarith [m.2, k.bar.2]⟩ (lower b c ⟨w * Complex.I - σ + m.1, back_far m hm w⟩ (state t))) := by
    rw [back_state, lower_state, lower_state, move_state, product_state, shared, e1, e2]
  rw [e, back_move, risen, product_comm (move k.bar _), product_entry, product_comm, ← move_add, lower_move, product_move]

/-- **These states have bounded lengths.** -/
theorem lifted_bounded (hs : 1 / 2 < σ) (a b c : Bool) (m : Ahead) (hm : 1 / 2 + σ < m.1.re) (t : Acts) : ∃ C, 0 ≤ C ∧ ∀ w, ‖lifted hs a b c m hm t w‖ ≤ C := by
  let V : Set ℂ := {ζ | ζ.im = 0}
  have hm' : m.bar.1.re = m.1.re := Complex.conj_re _
  -- the state without its last letter, and its reflection
  have r : Tied V fun ζ => shift m (wipe b c (ζ * Complex.I - σ + m.1) t) := ((Tied.const t).wipe (y := fun ζ => ζ * Complex.I - σ + m.1) (by fun_prop) (fun ζ h => by
    have : ζ.im = 0 := h
    simp [this]
    linarith) b c).map _
  have l : Tied V fun ζ => shift m.bar (wipe b c (-(ζ * Complex.I) - σ + m.bar.1) (bar facing t)) := ((Tied.const (bar facing t)).wipe (y := fun ζ => -(ζ * Complex.I) - σ + m.bar.1) (by fun_prop) (fun ζ h => by
    have : ζ.im = 0 := h
    simp [this, hm']
    linarith) b c).map _
  have one : ∀ (e f g h : Bool), Calm V fun ζ => meet (wipe e f (σ - ζ * Complex.I) (shift m.bar (wipe b c (-(ζ * Complex.I) - σ + m.bar.1) (bar facing t)))) (wipe g h (σ + ζ * Complex.I) (shift m (wipe b c (ζ * Complex.I - σ + m.1) t))) := fun e f g h =>
    (l.wipe (y := fun ζ => σ - ζ * Complex.I) (by fun_prop) (fun ζ h => by
      have : ζ.im = 0 := h
      simpa [this] using hs.le) e f).pair (r.wipe (y := fun ζ => σ + ζ * Complex.I) (by fun_prop) (fun ζ h => by
      have : ζ.im = 0 := h
      simpa [this] using hs.le) g h) meet
  choose D hD using fun e f g h => (one e f g h).2
  -- the length in terms of these overlaps
  have len : ∀ w : ℝ, ⟪lifted hs a b c m hm t w, lifted hs a b c m hm t w⟫_ℂ = ((2 * σ : ℂ) ^ 2 - 1)⁻¹ * (2 * σ * (2 * σ - 1) * meet (wipe a c (σ - w * Complex.I) (shift m.bar (wipe b c (-(w * Complex.I) - σ + m.bar.1) (bar facing t)))) (wipe a c (σ + w * Complex.I) (shift m (wipe b c (w * Complex.I - σ + m.1) t)))
      + 2 * σ * meet (wipe a c (σ - w * Complex.I) (shift m.bar (wipe b c (-(w * Complex.I) - σ + m.bar.1) (bar facing t)))) (wipe a c (σ + w * Complex.I) (shift m (wipe b c (w * Complex.I - σ + m.1) t)))
      + ∑ n, ((2 * σ - 1) * meet (wipe a n (σ - w * Complex.I) (shift m.bar (wipe b c (-(w * Complex.I) - σ + m.bar.1) (bar facing t)))) (wipe a n (σ + w * Complex.I) (shift m (wipe b c (w * Complex.I - σ + m.1) t)))
        + meet (wipe a n (σ - w * Complex.I) (shift m.bar (wipe b c (-(w * Complex.I) - σ + m.bar.1) (bar facing t)))) (wipe a n (σ + w * Complex.I) (shift m (wipe b c (w * Complex.I - σ + m.1) t))))) := fun w => by
    let y : Right := ⟨w * Complex.I - σ + m.1, back_far m hm w⟩
    have hy : y.bar.1 = -((w : ℂ) * Complex.I) - σ + m.bar.1 := by
      show conj ((w : ℂ) * Complex.I - σ + m.1) = _
      rw [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal, mul_neg]
      rfl
    have hz : (aside hs w).bar.1 = σ + (w : ℂ) * Complex.I := by
      show conj (σ - (w : ℂ) * Complex.I) = _
      rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal, mul_neg, sub_neg_eq_add]
    have sum : (aside hs w).bar.1 + (aside hs w).1 = 2 * σ := by
      rw [hz]
      show σ + (w : ℂ) * Complex.I + (σ - (w : ℂ) * Complex.I) = 2 * σ
      ring
    have h : product (back (entry a c (aside hs w) (move m (lower b c y (state t))))) (entry a c (aside hs w) (move m (lower b c y (state t)))) = product (move m.bar (lower b c y.bar (back (state t)))) (lower a c (aside hs w).bar (entry a c (aside hs w) (move m (lower b c y (state t))))) := by
      rw [back_entry, product_entry, back_move, back_lower]
    refine Eq.trans (show _ = _ from h) ?_
    have m' : ∀ (p : State) (e f : Bool) (x : State), product p (entry e f (aside hs w) x) = product (lower e f (aside hs w) p) x := fun p e f x => by rw [product_comm, product_entry, product_comm]
    rw [exchange, sum]
    simp only [if_true, map_smul, map_add, map_sum, m', smul_eq_mul, back_state, lower_state, move_state, product_state, hy, hz]
    rfl
  let E := ‖(2 * σ : ℂ) ^ 2 - 1‖⁻¹ * (‖(2 * σ * (2 * σ - 1) : ℂ)‖ * |D a c a c| + ‖(2 * σ : ℂ)‖ * |D a c a c| + ∑ n, (‖(2 * σ - 1 : ℂ)‖ * |D a n a n| + |D a n a n|))
  have E0 : 0 ≤ E := by positivity
  refine ⟨Real.sqrt E, Real.sqrt_nonneg _, fun w => Real.le_sqrt_of_sq_le ?_⟩
  have hw : (w : ℂ) ∈ V := Complex.ofReal_im w
  have bound : ∀ e f g h, _ ≤ |D e f g h| := fun e f g h => (hD e f g h w hw).trans (le_abs_self _)
  have n : ‖lifted hs a b c m hm t w‖ ^ 2 = ‖⟪lifted hs a b c m hm t w, lifted hs a b c m hm t w⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  rw [n, len, norm_mul, norm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => (norm_add_le _ _).trans (add_le_add ?_ (bound a n a n)))))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bound a c a c) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bound a c a c) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bound a n a n) (norm_nonneg _)

/-- A weight that is smooth up to the height `σ` and stays below a function that can be integrated and dies out. -/
structure Soft (σ : ℝ) (f : ℝ → ℝ) : Prop where
  continued : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (band σ) ∧ (∀ t : ℝ, φ t = f t) ∧ ∃ D : ℝ → ℝ, Integrable D ∧ (∀ s : ℕ → ℝ, (∀ n, |s n| = n) → Tendsto (fun n => D (s n)) atTop (𝓝 0)) ∧ ∀ x y : ℝ, 0 ≤ y → y ≤ σ → ‖φ (x + y * Complex.I)‖ ≤ D x

variable {f : ℝ → ℝ}

theorem Soft.integrable (s0 : 0 ≤ σ) (hf : Soft σ f) : Integrable f := by
  obtain ⟨φ, smooth, real, D, Di, Dz, low⟩ := hf.continued
  have h := (lift Di Dz s0 smooth low).1
  simp only [real] at h
  exact (Complex.reCLM.integrable_comp h).congr (Eventually.of_forall fun t => Complex.ofReal_re _)

theorem slice (hs : 1 / 2 < σ) (hf : Soft σ f) (a a' d : Bool) (u : Deep (1 / 2)) (hu : u.1 ∈ Deep (1 / 2 + σ)) : ∃ C, ∀ v : Deep (1 / 2), Integrable (fun w : ℝ => (f w : ℂ) * ⟪feel a d w v, feel a' d w u⟫_ℂ) ∧ ‖∫ w : ℝ, (f w : ℂ) * ⟪feel a d w v, feel a' d w u⟫_ℂ‖ ≤ C * ‖v.1‖ := by
  obtain ⟨φ, smooth, real, D, Di, Dz, low⟩ := hf.continued
  obtain ⟨m, hm, r, hr⟩ := hu
  obtain ⟨t, ht⟩ := state_surjective r
  obtain ⟨B, B0, hB⟩ := lifted_bounded hs a a' d m hm t
  have s0 : 0 ≤ σ := by linarith
  refine ⟨B * ∫ w, D w, fun v => ?_⟩
  obtain ⟨k, hk, q, hq⟩ := v.2
  obtain ⟨s, hs'⟩ := state_surjective q
  obtain ⟨sm, E, hE⟩ := band_calm a a' d hk hm s t
  have at_real : ∀ w : ℝ, φ w * shared a a' d k m s t w = (f w : ℂ) * ⟪feel a d w v, feel a' d w u⟫_ℂ := fun w => by
    rw [real, shared_real a a' d hk (by linarith) s t (v := v) (u := u) (by rw [hs']; exact hq) (by rw [ht]; exact hr)]
  have D0 : ∀ x, 0 ≤ D x := fun x => (norm_nonneg _).trans (low x 0 le_rfl s0)
  obtain ⟨i0, i1, e⟩ := lift (H := fun ζ => φ ζ * shared a a' d k m s t ζ) (D := fun x => D x * |E|) (Di.mul_const _) (fun s hs => by simpa using (Dz s hs).mul_const |E|) s0 (smooth.mul sm) fun x y h0 h1 => by
    rw [norm_mul]
    have g := hE (x + y * Complex.I) ⟨by simpa using h0, by simpa using h1⟩
    exact mul_le_mul (low x y h0 h1) (g.trans (le_abs_self E)) (norm_nonneg _) (D0 x)
  simp only [at_real] at i0 e
  refine ⟨i0, ?_⟩
  rw [e]
  have est : ∀ w : ℝ, ‖φ (w + σ * Complex.I) * shared a a' d k m s t (w + σ * Complex.I)‖ ≤ B * ‖v.1‖ * D w := fun w => by
    have o : shared a a' d k m s t (w + σ * Complex.I) = ⟪v.1, lifted hs a a' d m hm t w⟫_ℂ := by
      rw [shared_lift hs a a' d k m hm s t w, ← hq, ← hs']
      rfl
    rw [norm_mul, o]
    calc _ ≤ D w * (‖v.1‖ * B) := mul_le_mul (low w σ s0 le_rfl) ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB w) (norm_nonneg _))) (norm_nonneg _) (D0 w)
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (Di.const_mul _) (Eventually.of_forall est)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

/-- The average of the entry `M^{ab}` with the weight `f`, between two states. -/
noncomputable def blend (f : ℝ → ℝ) (a a' : Bool) (v u : Deep (1 / 2)) : ℂ := ∫ w : ℝ, (f w : ℂ) * metric w a a' v u

theorem blend_bounded (hs : 1 / 2 < σ) (hf : Soft σ f) (a a' : Bool) (u : Deep (1 / 2)) (hu : u.1 ∈ Deep (1 / 2 + σ)) : ∃ C, ∀ v : Deep (1 / 2), Integrable (fun w : ℝ => (f w : ℂ) * metric w a a' v u) ∧ ‖blend f a a' v u‖ ≤ C * ‖v.1‖ := by
  obtain ⟨C, hC⟩ := slice hs hf a a' true u hu
  obtain ⟨D, hD⟩ := slice hs hf a a' false u hu
  refine ⟨C + D, fun v => ?_⟩
  have e : (fun w : ℝ => (f w : ℂ) * metric w a a' v u) = fun w : ℝ => (f w : ℂ) * ⟪feel a true w v, feel a' true w u⟫_ℂ + (f w : ℂ) * ⟪feel a false w v, feel a' false w u⟫_ℂ := by
    funext w
    rw [metric, Fintype.sum_bool, mul_add]
  refine ⟨by rw [e]; exact (hC v).1.add (hD v).1, ?_⟩
  rw [blend, e, integral_add (hC v).1 (hD v).1, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC v).2 (hD v).2)

theorem blend_conj (f : ℝ → ℝ) (a a' : Bool) (v u : Deep (1 / 2)) : conj (blend f a a' v u) = blend f a' a u v := by
  rw [blend, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show conj ((f w : ℂ) * metric w a a' v u) = _
  rw [map_mul, Complex.conj_ofReal, metric_conj]

/-- A bounded functional on the dense set belongs to a vector. -/
theorem owned (l : Deep (1 / 2) → ℂ) (add : ∀ u v, l (u + v) = l u + l v) (mul : ∀ (k : ℂ) u, l (k • u) = k * l u) {C : ℝ} (h : ∀ v, ‖l v‖ ≤ C * ‖v.1‖) : ∃ x : Space, ∀ v, ⟪x, among v⟫_ℂ = l v := by
  let L : Deep (1 / 2) →L[ℂ] ℂ := LinearMap.mkContinuous { toFun := l, map_add' := add, map_smul' := fun k v => by rw [mul]; rfl } C h
  let e : Deep (1 / 2) →L[ℂ] Space := among.toContinuousLinearMap
  have ind : IsUniformInducing e := among.isometry.isUniformInducing
  refine ⟨(InnerProductSpace.toDual ℂ Space).symm (L.extend e among_dense ind), fun v => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ContinuousLinearMap.extend_eq L e among_dense ind v

/-- **The average belongs to a vector.** -/
theorem blend_vector (hs : 1 / 2 < σ) (hf : Soft σ f) (a a' : Bool) (u : Deep (1 / 2)) (hu : u.1 ∈ Deep (1 / 2 + σ)) : ∃ x : Space, ∀ v, ⟪among v, x⟫_ℂ = blend f a a' v u := by
  obtain ⟨C, hC⟩ := blend_bounded hs hf a a' u hu
  have int : ∀ v, Integrable fun w : ℝ => (f w : ℂ) * metric w a' a u v := fun v => by
    refine (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hC v).1).congr (Eventually.of_forall fun w => ?_)
    show conj ((f w : ℂ) * metric w a a' v u) = _
    rw [map_mul, Complex.conj_ofReal, metric_conj]
  obtain ⟨x, hx⟩ := owned (fun v => blend f a' a u v) (fun v v' => by
    show blend f a' a u (v + v') = blend f a' a u v + blend f a' a u v'
    rw [blend, blend, blend, ← integral_add (int v) (int v')]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only [metric_add, mul_add])) (fun k v => by
    show blend f a' a u (k • v) = k * blend f a' a u v
    rw [blend, blend, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only [metric_smul]; ring)) (C := C) fun v => by
      show ‖blend f a' a u v‖ ≤ _
      rw [← blend_conj, RCLike.norm_conj]
      exact (hC v).2
  exact ⟨x, fun v => by rw [← inner_conj_symm, hx, blend_conj]⟩

/-- The states for which the averages are defined, among those for which the metric has mean values. -/
noncomputable def ground (σ : ℝ) : Submodule ℂ (Deep (1 / 2)) := (Deep (1 / 2 + σ)).comap (Deep (1 / 2)).subtype

/-- **The averaged metric as an operator**, for every soft weight. -/
noncomputable def smear (hs : 1 / 2 < σ) (hf : Soft σ f) (a a' : Bool) : ground σ →ₗ[ℂ] Space where
  toFun u := (blend_vector hs hf a a' u.1 u.2).choose
  map_add' u u' := told fun v => by
    obtain ⟨C, hC⟩ := blend_bounded hs hf a a' u.1 u.2
    obtain ⟨C', hC'⟩ := blend_bounded hs hf a a' u'.1 u'.2
    rw [inner_add_right, (blend_vector hs hf a a' (u + u').1 (u + u').2).choose_spec, (blend_vector hs hf a a' u.1 u.2).choose_spec, (blend_vector hs hf a a' u'.1 u'.2).choose_spec, blend, blend, blend, ← integral_add (hC v).1 (hC' v).1]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have : (u + u').1 = u.1 + u'.1 := rfl
    simp only [this, metric_add, mul_add]
  map_smul' k u := told fun v => by
    rw [RingHom.id_apply, inner_smul_right, (blend_vector hs hf a a' (k • u).1 (k • u).2).choose_spec, (blend_vector hs hf a a' u.1 u.2).choose_spec, blend, blend, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have : (k • u).1 = k • u.1 := rfl
    simp only [this, metric_smul]
    ring

/-- **Its matrix elements are the averages.** -/
theorem smear_inner (hs : 1 / 2 < σ) (hf : Soft σ f) (a a' : Bool) (v : Deep (1 / 2)) (u : ground σ) : ⟪among v, smear hs hf a a' u⟫_ℂ = blend f a a' v u.1 := (blend_vector hs hf a a' u.1 u.2).choose_spec v

/-- **It is symmetric in the two directions.** -/
theorem smear_swap (hs : 1 / 2 < σ) (hf : Soft σ f) (a a' : Bool) : smear hs hf a a' = smear hs hf a' a := LinearMap.ext fun u => told fun v => by
  rw [smear_inner, smear_inner, blend, blend]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only [metric_symm w a a'])

/-- **It is a symmetric operator.** -/
theorem smear_symmetric (hs : 1 / 2 < σ) (hf : Soft σ f) (a a' : Bool) (v u : ground σ) : ⟪smear hs hf a a' v, among u.1⟫_ℂ = ⟪among v.1, smear hs hf a a' u⟫_ℂ := by
  rw [smear_swap hs hf a a', ← inner_conj_symm, smear_inner, blend_conj, smear_swap hs hf a' a, smear_inner]

/-- **It comes near to every state.** -/
theorem ground_dense (hs : 1 / 2 < σ) : Dense (among '' (ground σ : Set (Deep (1 / 2)))) := by
  refine (deep_dense (1 / 2 + σ)).mono ?_
  rintro _ ⟨u, ⟨k, hk, q, rfl⟩, rfl⟩
  exact ⟨⟨slide k q, ⟨k, by linarith, q, rfl⟩⟩, ⟨k, hk, q, rfl⟩, rfl⟩

#print axioms band_calm
#print axioms back_far
#print axioms shared_lift
#print axioms lifted_bounded
#print axioms Soft.integrable
#print axioms slice
#print axioms blend_bounded
#print axioms blend_conj
#print axioms owned
#print axioms blend_vector
#print axioms smear_inner
#print axioms smear_swap
#print axioms smear_symmetric
#print axioms ground_dense
end Grasp
