import Observe
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/- **The averaged metric is an operator.** The average of the metric over a bell curve in time is a symmetric and positive operator on a dense set of states. Time carries these operators along. -/
namespace Averages
open Swaps Mirror Weave Entries Relations Conjugate Shift Symmetric Glide Evolve Faithful Metric Meek Window Observe
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

/-- States that come from a longer move also come from a shorter one. -/
theorem inside : Deep (3 / 2) ≤ Deep (1 / 2) := by
  rintro _ ⟨k, hk, q, rfl⟩
  exact ⟨k, by linarith, q, rfl⟩

/-- The same state among the larger set. -/
def wide (u : Deep (3 / 2)) : Deep (1 / 2) := ⟨u.1, inside u.2⟩

theorem part (a a' d : Bool) {b : ℝ} (hb : 0 < b) (c : ℝ) (u : Deep (3 / 2)) : ∃ C, ∀ v : Deep (1 / 2), Integrable (fun w : ℝ => (bell b c w : ℂ) * ⟪feel a d w v, feel a' d w (wide u)⟫_ℂ) ∧ ‖∫ w : ℝ, (bell b c w : ℂ) * ⟪feel a d w v, feel a' d w (wide u)⟫_ℂ‖ ≤ C * ‖v.1‖ := by
  obtain ⟨m, hm, r, hr⟩ := u.2
  obtain ⟨t, ht⟩ := state_surjective r
  obtain ⟨B, B0, hB⟩ := made_bounded a a' d m hm t
  refine ⟨Real.exp b * B * ∫ w, bell b c w, fun v => ?_⟩
  obtain ⟨k, hk, q, hq⟩ := v.2
  obtain ⟨s, hs⟩ := state_surjective q
  obtain ⟨sm, D, hD⟩ := shared_calm a a' d hk hm s t
  have at_real : ∀ w : ℝ, bellC b c w * shared a a' d k m s t w = (bell b c w : ℂ) * ⟪feel a d w v, feel a' d w (wide u)⟫_ℂ := fun w => by
    rw [bellC_real, shared_real a a' d hk (by linarith) s t (v := v) (u := wide u) (by rw [hs]; exact hq) (by rw [ht]; exact hr)]
  obtain ⟨i0, i1, e⟩ := up (H := fun ζ => bellC b c ζ * shared a a' d k m s t ζ) (b := b) (c := c) (C := Real.exp b * |D|) hb ((bellC_smooth b c).differentiableOn.mul sm) fun x y h0 h1 => by
    rw [norm_mul]
    have g := hD (x + y * Complex.I) ⟨by simpa using h0, by simpa using h1⟩
    calc _ ≤ Real.exp b * bell b c x * |D| := mul_le_mul (bellC_low hb c x h0 h1) (g.trans (le_abs_self D)) (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (bell_pos _ _ _).le)
      _ = _ := by ring
  simp only [at_real] at i0 e
  refine ⟨i0, ?_⟩
  rw [e]
  have low : ∀ w : ℝ, ‖bellC b c (w + Complex.I) * shared a a' d k m s t (w + Complex.I)‖ ≤ Real.exp b * B * ‖v.1‖ * bell b c w := fun w => by
    have o : shared a a' d k m s t (w + Complex.I) = ⟪v.1, built a a' d m hm t w⟫_ℂ := by
      rw [shared_up a a' d k m hm s t w, ← hq, ← hs]
      rfl
    have g := bellC_low hb c w zero_le_one le_rfl
    rw [Complex.ofReal_one, one_mul] at g
    rw [norm_mul, o]
    calc _ ≤ Real.exp b * bell b c w * (‖v.1‖ * B) := mul_le_mul g ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB w) (norm_nonneg _))) (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (bell_pos _ _ _).le)
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le ((bell_integrable hb c).const_mul _) (Eventually.of_forall low)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

/-- **The average of the metric over the bell curve**, between two states. -/
noncomputable def mean (b c : ℝ) (a a' : Bool) (v u : Deep (1 / 2)) : ℂ := ∫ w : ℝ, (bell b c w : ℂ) * metric w a a' v u

theorem mean_bounded {b : ℝ} (hb : 0 < b) (c : ℝ) (a a' : Bool) (u : Deep (3 / 2)) : ∃ C, ∀ v : Deep (1 / 2), Integrable (fun w : ℝ => (bell b c w : ℂ) * metric w a a' v (wide u)) ∧ ‖mean b c a a' v (wide u)‖ ≤ C * ‖v.1‖ := by
  obtain ⟨C, hC⟩ := part a a' true hb c u
  obtain ⟨D, hD⟩ := part a a' false hb c u
  refine ⟨C + D, fun v => ?_⟩
  have e : (fun w : ℝ => (bell b c w : ℂ) * metric w a a' v (wide u)) = fun w : ℝ => (bell b c w : ℂ) * ⟪feel a true w v, feel a' true w (wide u)⟫_ℂ + (bell b c w : ℂ) * ⟪feel a false w v, feel a' false w (wide u)⟫_ℂ := by
    funext w
    rw [metric, Fintype.sum_bool, mul_add]
  refine ⟨by rw [e]; exact (hC v).1.add (hD v).1, ?_⟩
  rw [mean, e, integral_add (hC v).1 (hD v).1, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC v).2 (hD v).2)

theorem mean_conj (b c : ℝ) (a a' : Bool) (v u : Deep (1 / 2)) : conj (mean b c a a' v u) = mean b c a' a u v := by
  rw [mean, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show conj ((bell b c w : ℂ) * metric w a a' v u) = _
  rw [map_mul, Complex.conj_ofReal, metric_conj]

theorem metric_add (w : ℝ) (a a' : Bool) (v u u' : Deep (1 / 2)) : metric w a a' v (u + u') = metric w a a' v u + metric w a a' v u' := by
  simp only [metric, feel_add, inner_add_right, Finset.sum_add_distrib]

theorem metric_smul (w : ℝ) (a a' : Bool) (v u : Deep (1 / 2)) (k : ℂ) : metric w a a' v (k • u) = k * metric w a a' v u := by
  simp only [metric, feel_smul, inner_smul_right, Finset.mul_sum]

/-- The states among the smaller set, as members of the Hilbert space. -/
noncomputable def among : Deep (1 / 2) →ₗᵢ[ℂ] Space := into.comp (Deep (1 / 2)).subtypeₗᵢ

theorem among_dense : DenseRange among := by
  have h := deep_dense (1 / 2)
  have : Set.range among = into '' (Deep (1 / 2) : Set Waves) := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v.1, v.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  rw [DenseRange, this]
  exact h

/-- Vectors with the same overlaps are equal. -/
theorem told {x y : Space} (h : ∀ v, ⟪among v, x⟫_ℂ = ⟪among v, y⟫_ℂ) : x = y := by
  have f : (fun v => ⟪v, x⟫_ℂ) = fun v => ⟪v, y⟫_ℂ := among_dense.equalizer (by fun_prop) (by fun_prop) (funext h)
  exact ext_inner_left ℂ fun v => congrFun f v

/-- **The average belongs to a vector of the Hilbert space.** -/
theorem vector {b : ℝ} (hb : 0 < b) (c : ℝ) (a a' : Bool) (u : Deep (3 / 2)) : ∃ x : Space, ∀ v, ⟪among v, x⟫_ℂ = mean b c a a' v (wide u) := by
  obtain ⟨C, hC⟩ := mean_bounded hb c a a' u
  have int : ∀ v, Integrable fun w : ℝ => (bell b c w : ℂ) * metric w a' a (wide u) v := fun v => by
    have := (hC v).1.norm
    have i := (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hC v).1)
    refine i.congr (Eventually.of_forall fun w => ?_)
    show conj ((bell b c w : ℂ) * metric w a a' v (wide u)) = _
    rw [map_mul, Complex.conj_ofReal, metric_conj]
  let l : Deep (1 / 2) →ₗ[ℂ] ℂ :=
    { toFun := fun v => mean b c a' a (wide u) v
      map_add' := fun v v' => by
        rw [mean, mean, mean, ← integral_add (int v) (int v')]
        exact integral_congr_ae (Eventually.of_forall fun w => by simp only [metric_add, mul_add])
      map_smul' := fun k v => by
        rw [mean, mean, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun w => by simp only [metric_smul]; ring) }
  let L : Deep (1 / 2) →L[ℂ] ℂ := l.mkContinuous C fun v => by
    have := (hC v).2
    rw [← RCLike.norm_conj, mean_conj] at this
    exact this
  let e : Deep (1 / 2) →L[ℂ] Space := among.toContinuousLinearMap
  have ind : IsUniformInducing e := among.isometry.isUniformInducing
  refine ⟨(InnerProductSpace.toDual ℂ Space).symm (L.extend e among_dense ind), fun v => ?_⟩
  have h : ⟪(InnerProductSpace.toDual ℂ Space).symm (L.extend e among_dense ind), among v⟫_ℂ = mean b c a' a (wide u) v := by
    rw [InnerProductSpace.toDual_symm_apply]
    exact ContinuousLinearMap.extend_eq L e among_dense ind v
  rw [← inner_conj_symm, h, mean_conj]

/-- **The averaged metric as an operator.** -/
noncomputable def average {b : ℝ} (hb : 0 < b) (c : ℝ) (a a' : Bool) : Deep (3 / 2) →ₗ[ℂ] Space where
  toFun u := (vector hb c a a' u).choose
  map_add' u u' := told fun v => by
    obtain ⟨C, hC⟩ := mean_bounded hb c a a' u
    obtain ⟨C', hC'⟩ := mean_bounded hb c a a' u'
    rw [inner_add_right, (vector hb c a a' _).choose_spec, (vector hb c a a' _).choose_spec, (vector hb c a a' _).choose_spec, mean, mean, mean, ← integral_add (hC v).1 (hC' v).1]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have : wide (u + u') = wide u + wide u' := rfl
    simp only [this, metric_add, mul_add]
  map_smul' k u := told fun v => by
    rw [RingHom.id_apply, inner_smul_right, (vector hb c a a' _).choose_spec, (vector hb c a a' _).choose_spec, mean, mean, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have : wide (k • u) = k • wide u := rfl
    simp only [this, metric_smul]
    ring

/-- **Its matrix elements are the averages of the metric.** -/
theorem average_inner {b : ℝ} (hb : 0 < b) (c : ℝ) (a a' : Bool) (v : Deep (1 / 2)) (u : Deep (3 / 2)) : ⟪among v, average hb c a a' u⟫_ℂ = mean b c a a' v (wide u) := (vector hb c a a' u).choose_spec v

/-- **It is symmetric in the two directions.** -/
theorem average_swap {b : ℝ} (hb : 0 < b) (c : ℝ) (a a' : Bool) : average hb c a a' = average hb c a' a := LinearMap.ext fun u => told fun v => by
  rw [average_inner, average_inner, mean, mean]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only [metric_symm w a a'])

/-- **It is a symmetric operator.** -/
theorem average_symmetric {b : ℝ} (hb : 0 < b) (c : ℝ) (a a' : Bool) (v u : Deep (3 / 2)) : ⟪average hb c a a' v, among (wide u)⟫_ℂ = ⟪among (wide v), average hb c a a' u⟫_ℂ := by
  rw [average_swap hb c a a', ← inner_conj_symm, average_inner, mean_conj, average_swap hb c a' a, average_inner]

/-- **It is positive**: averaged over any bell curve, every direction has a positive length in every state. -/
theorem average_pos {b : ℝ} (hb : 0 < b) (c : ℝ) {u : Deep (3 / 2)} (u0 : u ≠ 0) {x : Bool → ℝ} (x0 : x ≠ 0) : 0 < (∑ a, ∑ a', (x a * x a' : ℂ) * ⟪among (wide u), average hb c a a' u⟫_ℂ).re := by
  have u1 : wide u ≠ 0 := fun h => u0 (Subtype.ext (show u.1 = 0 from congrArg (fun z : Deep (1 / 2) => z.1) h))
  have int : ∀ a a', Integrable fun w : ℝ => bell b c w * shape w (wide u) a a' := fun a a' => by
    obtain ⟨C, hC⟩ := mean_bounded hb c a a' u
    refine (Complex.reCLM.integrable_comp (hC (wide u)).1).congr (Eventually.of_forall fun w => ?_)
    show ((bell b c w : ℂ) * metric w a a' (wide u) (wide u)).re = _
    rw [Complex.re_ofReal_mul]
    rfl
  have one : ∀ a a', ⟪among (wide u), average hb c a a' u⟫_ℂ = ((∫ w, bell b c w * shape w (wide u) a a' : ℝ) : ℂ) := fun a a' => by
    rw [average_inner, mean]
    refine Eq.trans ?_ integral_complex_ofReal
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only [shape_real, Complex.ofReal_mul])
  have all : (∑ a, ∑ a', (x a * x a' : ℂ) * ⟪among (wide u), average hb c a a' u⟫_ℂ).re = ∫ w, bell b c w * ∑ a, ∑ a', x a * shape w (wide u) a a' * x a' := by
    have r : (∑ a, ∑ a', (x a * x a' : ℂ) * ⟪among (wide u), average hb c a a' u⟫_ℂ) = ((∑ a, ∑ a', x a * x a' * ∫ w, bell b c w * shape w (wide u) a a' : ℝ) : ℂ) := by
      simp only [one]
      push_cast
      rfl
    rw [r, Complex.ofReal_re]
    simp only [← integral_const_mul]
    rw [Finset.sum_congr rfl fun a _ => (integral_finset_sum _ fun a' _ => (int a a').const_mul _).symm, ← integral_finset_sum _ fun a _ => integrable_finset_sum _ fun a' _ => (int a a').const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [Fintype.sum_bool]
    ring
  rw [all]
  have pos : ∀ w, 0 < bell b c w * ∑ a, ∑ a', x a * shape w (wide u) a a' * x a' := fun w => mul_pos (bell_pos _ _ _) (shape_pos w (wide u) u.2 u1 x0)
  have i : Integrable fun w => bell b c w * ∑ a, ∑ a', x a * shape w (wide u) a a' * x a' := by
    have := integrable_finset_sum Finset.univ fun a _ => integrable_finset_sum Finset.univ fun a' _ => (int a a').const_mul (x a * x a')
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only [Fintype.sum_bool]
    ring
  rw [integral_pos_iff_support_of_nonneg (fun w => (pos w).le) i]
  have s : Function.support (fun w => bell b c w * ∑ a, ∑ a', x a * shape w (wide u) a a' * x a') = Set.univ := Set.eq_univ_of_forall fun w => (pos w).ne'
  rw [s]
  simp

/-- **Time carries the averages along.** -/
theorem average_time {b : ℝ} (hb : 0 < b) (c t : ℝ) (a a' : Bool) (v u : Deep (3 / 2)) :
    ⟪among (wide ⟨pass t v.1, pass_deep t v.2⟩), average hb c a a' ⟨pass t u.1, pass_deep t u.2⟩⟫_ℂ = ⟪among (wide v), average hb (c + t) a a' u⟫_ℂ := by
  rw [average_inner, average_inner, mean, mean, ← integral_add_right_eq_self (fun w : ℝ => (bell b (c + t) w : ℂ) * metric w a a' (wide v) (wide u)) t]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have e : bell b (c + t) (w + t) = bell b c w := by simp only [bell, add_sub_add_right_eq_sub]
  have m := carried w t a a' (wide v) (wide u)
  simp only [e, ← m]
  rfl

#print axioms inside
#print axioms part
#print axioms mean_bounded
#print axioms mean_conj
#print axioms metric_add
#print axioms metric_smul
#print axioms among_dense
#print axioms told
#print axioms vector
#print axioms average_inner
#print axioms average_swap
#print axioms average_symmetric
#print axioms average_pos
#print axioms average_time
end Averages
