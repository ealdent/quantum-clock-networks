import Lone

/- **No sharp ends, first part: empty space.** Take the geometry on the axis and average it over time with any weight that vanishes on some stretch of time. The result, applied to empty space, is not a state. The only exception is the weight zero. -/
namespace Cuts
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve Faithful Metric Pulse Blur Lone Averages
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

/-- Empty space among the states for which the geometry has mean values. -/
noncomputable def void : Deep (1 / 2) := ⟨empty, empty_deep _⟩

/-- What a wave tells an instant about empty space. -/
theorem told_empty (a b : Bool) (w : ℝ) {z : ℂ} (h1 : 1 / 2 < z.re) (h : 1 < z.re) (m : create a b ⟨z, h1⟩ empty ∈ Deep (1 / 2)) :
    metric w a b ⟨create a b ⟨z, h1⟩ empty, m⟩ void = conj (if a = b then 1 + (z - 1 + w * Complex.I)⁻¹ else ((z - 1 + w * Complex.I)⁻¹ + (z + 1 + w * Complex.I)⁻¹) / 2) := by
  have n1 : z - 1 + w * Complex.I ≠ 0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
  have n2 : z + 1 + w * Complex.I ≠ 0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
  have n3 : (z + w * Complex.I) ^ 2 - 1 ≠ 0 := by
    rw [show (z + w * Complex.I) ^ 2 - 1 = (z - 1 + w * Complex.I) * (z + 1 + w * Complex.I) by ring]
    exact mul_ne_zero n1 n2
  have first : metric w a b ⟨create a b ⟨z, h1⟩ empty, m⟩ void = conj ⟪empty, feel a b w ⟨create a b ⟨z, h1⟩ empty, m⟩⟫_ℂ := by
    rw [inner_conj_symm, metric, void]
    simp only [feel_empty]
    cases b <;> simp
  rw [first]
  congr 1
  rw [feel_lone a b a b w h1 h m rfl]
  rw [show (z + w * Complex.I) ^ 2 - 1 = (z - 1 + w * Complex.I) * (z + 1 + w * Complex.I) by ring] at n3 ⊢
  cases a <;> cases b <;> simp only [if_true, reduceCtorEq, if_false, Fintype.sum_bool, inner_smul_right, inner_add_right, inner_zero_right, vacuum_single, mul_zero, mul_one, add_zero, zero_add] <;> field_simp <;> ring

variable {g : ℝ → ℂ}

/-- The heart of the matter: a trace that continues across the line belongs to nothing. -/
theorem gone (gi : Integrable g) {p q : ℝ} (pq : p < q) (gz : ∀ t ∈ Ioo p q, g t = 0) {H : ℂ → ℂ} (hd : DifferentiableOn ℂ H {z | -(1 / 2) < z.re}) {L : ℝ}
    (e : ∀ z : ℂ, L < z.re → H z = Ends.trace g z) : g =ᵐ[volume] 0 := by
  refine Ends.nowhere gi fun z hz => Ends.across gi pq gz (δ := 1 / 2) (by norm_num) hd (fun z z0 => ?_) hz
  refine Ends.unique (c := 0) (d := L) (hd.mono fun w hw => ?_) (fun w hw => ?_) e z0
  · have : 0 < w.re := hw
    show -(1 / 2) < w.re
    linarith
  · exact (Ends.trace_smooth gi gz (Or.inl (ne_of_gt hw))).differentiableWithinAt

theorem kernel_integrable (gi : Integrable g) {z : ℂ} (hz : 0 < z.re) : Integrable fun t : ℝ => g t * (z + t * Complex.I)⁻¹ := by
  refine (gi.norm.mul_const (z.re)⁻¹).mono' (gi.aestronglyMeasurable.mul ?_) (Eventually.of_forall fun t => ?_)
  · refine (Continuous.inv₀ (by fun_prop) fun t e => ?_).aestronglyMeasurable
    have := congrArg Complex.re e
    simp at this
    exact hz.ne' this
  · rw [norm_mul, norm_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ hz ?_) (norm_nonneg _)
    have := Ends.far z t
    rwa [abs_of_pos hz] at this

theorem lone_shift (a b : Bool) (x : Space) (n : ℝ) (hn : 1 ≤ n) : DifferentiableOn ℂ (fun z => ⟪x, lone a b (z + n)⟫_ℂ) {z | -(1 / 2) < z.re} :=
  ((lone_fair a b).smooth x).comp (f := fun z : ℂ => z + n) (differentiableOn_id.add_const _) fun z hz => by
    have : -(1 / 2) < z.re := hz
    show 1 / 2 < (z + n).re
    rw [Complex.add_re, Complex.ofReal_re]
    linarith

/-- **No sharp ends in empty space.** Let the weight `g` vanish on some stretch of time. Suppose there is a state `x` whose overlaps are the overlaps of empty space with the average of the entry `M^{ab}` over `g`. It is enough to know this for states whose high energies are damped as much as one likes. Then `g` is zero. -/
theorem no_sharp_ends (gi : Integrable g) {p q : ℝ} (pq : p < q) (gz : ∀ t ∈ Ioo p q, g t = 0) (a b : Bool) (R : ℝ) (x : Space)
    (h : ∀ u : Deep (1 / 2), u.1 ∈ Deep R → ⟪into u.1, x⟫_ℂ = ∫ w, g w * metric w a b u void) : g =ᵐ[volume] 0 := by
  let g' : ℝ → ℂ := fun t => conj (g t)
  have gi' : Integrable g' := Complex.conjCLE.toContinuousLinearMap.integrable_comp gi
  have gz' : ∀ t ∈ Ioo p q, g' t = 0 := fun t ht => by simp only [g', gz t ht, map_zero]
  suffices z : g' =ᵐ[volume] 0 by
    refine z.mono fun t ht => ?_
    have : conj (g t) = 0 := ht
    simpa using this
  let K : ℂ → ℝ → ℂ := fun z w => if a = b then 1 + (z - 1 + w * Complex.I)⁻¹ else ((z - 1 + w * Complex.I)⁻¹ + (z + 1 + w * Complex.I)⁻¹) / 2
  have big : ∀ z : ℂ, |R| + 1 < z.re → ⟪x, lone a b z⟫_ℂ = ∫ w, g' w * K z w := fun z hz => by
    have h1 : 1 / 2 < z.re := by linarith [abs_nonneg R]
    have h2 : 1 < z.re := by linarith [abs_nonneg R]
    have m := lone_deep a b (1 / 2) z (by rw [half]; linarith)
    have := h ⟨_, m⟩ (lone_deep a b R z (by linarith))
    simp only [told_empty a b _ h1 h2 m] at this
    rw [lone_eq a b h1, ← inner_conj_symm, this, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show conj (g w * conj (K z w)) = conj (g w) * K z w
    rw [map_mul, Complex.conj_conj]
  by_cases ab : a = b
  · refine gone gi' pq gz' (H := fun z => ⟪x, lone a b (z + (1 : ℝ))⟫_ℂ - ∫ t, g' t) ((lone_shift a b x 1 le_rfl).sub_const _) (L := |R|) fun z hz => ?_
    have z0 : 0 < z.re := by linarith [abs_nonneg R]
    show ⟪x, lone a b (z + (1 : ℝ))⟫_ℂ - _ = _
    rw [big (z + (1 : ℝ)) (by rw [Complex.add_re, Complex.ofReal_re]; linarith)]
    have e : ∀ w : ℝ, g' w * K (z + (1 : ℝ)) w = g' w + g' w * (z + w * Complex.I)⁻¹ := fun w => by
      simp only [K, if_pos ab]
      push_cast
      rw [add_sub_cancel_right]
      ring
    simp only [e]
    rw [integral_add gi' (kernel_integrable gi' z0), add_sub_cancel_left]
    rfl
  · have t2 : DifferentiableOn ℂ (fun z => Ends.trace g' (z + 2)) {z | -(1 / 2) < z.re} := fun z hz => by
      have hz' : -(1 / 2) < z.re := hz
      have n : (z + 2).re ≠ 0 := by rw [Complex.add_re]; norm_num; linarith
      exact ((Ends.trace_smooth gi' gz' (Or.inl n)).comp z (differentiableAt_id.add_const 2)).differentiableWithinAt
    refine gone gi' pq gz' (H := fun z => 2 * ⟪x, lone a b (z + (1 : ℝ))⟫_ℂ - Ends.trace g' (z + 2)) (((lone_shift a b x 1 le_rfl).const_mul 2).sub t2) (L := |R|) fun z hz => ?_
    have z0 : 0 < z.re := by linarith [abs_nonneg R]
    have z2 : 0 < (z + 2).re := by rw [Complex.add_re]; norm_num; linarith
    show 2 * ⟪x, lone a b (z + (1 : ℝ))⟫_ℂ - _ = _
    rw [big (z + (1 : ℝ)) (by rw [Complex.add_re, Complex.ofReal_re]; linarith), ← integral_const_mul]
    have e : ∀ w : ℝ, 2 * (g' w * K (z + (1 : ℝ)) w) = g' w * (z + w * Complex.I)⁻¹ + g' w * (z + 2 + w * Complex.I)⁻¹ := fun w => by
      simp only [K, if_neg ab]
      push_cast
      rw [add_sub_cancel_right, show z + 1 + 1 = z + 2 by ring]
      ring
    simp only [e]
    rw [integral_add (kernel_integrable gi' z0) (kernel_integrable gi' z2)]
    exact add_sub_cancel_right _ _

#print axioms told_empty
#print axioms gone
#print axioms kernel_integrable
#print axioms lone_shift
#print axioms no_sharp_ends
end Cuts
