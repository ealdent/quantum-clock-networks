import Litbody

/- **A body that feels the field of the light by finitely many quantities.** The force of the light `z` is the sum of `e c z • p c`, where the `p c` are fixed quantities of the body, for example the three parts of the dipole of an atom, and the `e c z` are the real parts of the field at the place of the body. `lit_of_parts` shows that the bounds of `Litbody.Lit` then follow from bounds for the field alone: for the mean of its square, for the mean square of its sum over the time, and for how fast it changes. -/
namespace Dipoles
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open Courses Meanbound Bodycourse Drifting Litbody

variable {Ω : Type*} [MeasurableSpace Ω] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {ι : Type*} [Fintype ι]

/-- The size of the body's quantities. -/
noncomputable def reach (p : ι → W →L[ℂ] W) : ℝ := √(∑ c, ‖p c‖ ^ 2)

/-- The force is at most the reach of the body times the size of the field. -/
theorem sum_small (p : ι → W →L[ℂ] W) (e : ι → ℝ) : ‖∑ c, e c • p c‖ ≤ reach p * √(∑ c, e c ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  have k := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun c => ‖p c‖) fun c => |e c|
  simp only [sq_abs] at k
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_)) k
  rw [norm_smul, Real.norm_eq_abs, mul_comm]

theorem sum_small_sq (p : ι → W →L[ℂ] W) (e : ι → ℝ) : ‖∑ c, e c • p c‖ ^ 2 ≤ reach p ^ 2 * ∑ c, e c ^ 2 := by
  have k := pow_le_pow_left₀ (norm_nonneg _) (sum_small p e) 2
  rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun c _ => sq_nonneg (e c))] at k

theorem sum_mem (p : ι → W →L[ℂ] W) (e : ι → ℝ) : ∑ c, e c • p c ∈ Submodule.span ℝ (Set.range p) :=
  Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

theorem sum_meas (p : ι → W →L[ℂ] W) {e : ι → Ω → ℝ} (me : ∀ c, Measurable (e c)) : StronglyMeasurable fun z => ∑ c, e c z • p c :=
  Finset.stronglyMeasurable_fun_sum _ fun c _ => (me c).stronglyMeasurable.smul_const _

theorem parts_meas {e : ι → Ω → ℝ} (me : ∀ c, Measurable (e c)) : Measurable fun z => ∑ c, e c z ^ 2 :=
  Finset.measurable_fun_sum _ fun c _ => (me c).pow_const 2

variable [CompleteSpace W]

/-- **The bounds for the field give the bounds of `Litbody.Lit`.**
* `field`: `K ^ 2` bounds the mean square of the field at each time up to `T`, with the weight of the body at the time zero.
* `a`, `pot`, `sums`: `a c u z` is the part `c` of the field added up over the time `u`, and `A ^ 2` bounds the mean square of the sum over the time `T`.
* `turns`: during the short time `s` the field changes at most at the rate `L`, in the mean square. -/
theorem lit_of_parts {μ : Measure Ω} {τ : ℝ → Ω → Ω} {R : ℝ → W ≃ₗᵢ[ℂ] W} {x r : Ω → W} {E g : ℝ} {h : W →L[ℂ] W} {p : ι → W →L[ℂ] W} {e : ι → Ω → ℝ} {K A L T s : ℝ}
    (course : Course μ τ R (fun z => ∑ c, e c z • p c) x r E g) (law : Law R h) (self : adjoint h = h)
    (flow : Measurable fun q : ℝ × Ω => τ q.1 q.2) (state : StronglyMeasurable x) (remainder : StronglyMeasurable r) (me : ∀ c, Measurable (e c))
    (g0 : 0 ≤ g) (K0 : 0 ≤ K) (A0 : 0 ≤ A) (L0 : 0 ≤ L) (s0 : 0 < s) (sT : s ≤ T)
    (field : ∀ u, 0 ≤ u → u ≤ T → Atmost μ (fun z => (∑ c, e c (τ u z) ^ 2) * ‖x z‖ ^ 2) (K ^ 2))
    {a : ι → ℝ → Ω → ℝ} (pot : ∀ c z u, HasDerivAt (fun u => a c u z) (e c (τ u z)) u) (ma : ∀ c, Measurable fun z => a c T z - a c 0 z)
    (sums : Atmost μ (fun z => (∑ c, (a c T z - a c 0 z) ^ 2) * ‖x z‖ ^ 2) (A ^ 2))
    (turns : ∀ u, 0 ≤ u → u ≤ s → Atmost μ (fun z => (∑ c, (e c (τ u z) - e c z) ^ 2) * ‖x z‖ ^ 2) ((L * u) ^ 2)) :
    Lit μ τ R (fun z => ∑ c, e c z • p c) x r E g h (Submodule.span ℝ (Set.range p)) (fun z => √(∑ c, e c z ^ 2)) (reach p) K (reach p * A) (reach p * L) T s := by
  have r0 : 0 ≤ reach p := Real.sqrt_nonneg _
  have pos : ∀ z, 0 ≤ ∑ c, e c z ^ 2 := fun z => Finset.sum_nonneg fun c _ => sq_nonneg _
  have scaled : ∀ {f : Ω → ι → ℝ} {B : ℝ}, Atmost μ (fun z => (∑ c, f z c ^ 2) * ‖x z‖ ^ 2) (B ^ 2) → Atmost μ (fun z => ‖∑ c, f z c • p c‖ ^ 2 * ‖x z‖ ^ 2) ((reach p * B) ^ 2) := fun {f B} k =>
    ((k.const_mul (sq_nonneg (reach p))).weaken (le_of_eq (mul_pow _ _ _).symm)).mono fun z => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (sum_small_sq p (f z)) (sq_nonneg _)
  refine
    { course := course, law := law, self := self, inD := fun z => sum_mem p _, g0 := g0, A0 := mul_nonneg r0 A0, L0 := mul_nonneg r0 L0, s0 := s0, sT := sT,
      seen := { flow := flow, state := state, remainder := remainder, forces := sum_meas p me, size := (parts_meas me).sqrt, pos := fun z => Real.sqrt_nonneg _, force := fun z => sum_small p _, d0 := r0, K0 := K0,
                field := fun u u0 uT => (field u u0 uT).mono fun z => by rw [Real.sq_sqrt (pos _)] },
      potential := ⟨fun u z => ∑ c, a c u z • p c, fun z u => HasDerivAt.fun_sum fun c _ => (pot c z u).smul_const (p c), ?_, ?_⟩,
      turns := fun u u0 us => ?_ }
  · have e1 : (fun z => ∑ c, a c T z • p c - ∑ c, a c 0 z • p c) = fun z => ∑ c, (a c T z - a c 0 z) • p c := funext fun z => by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ => (sub_smul _ _ _).symm
    rw [e1]
    exact sum_meas p ma
  · have k := scaled (f := fun z c => a c T z - a c 0 z) sums
    refine k.mono fun z => le_of_eq ?_
    rw [← Finset.sum_sub_distrib]
    exact congrArg (fun X : W →L[ℂ] W => ‖X‖ ^ 2 * ‖x z‖ ^ 2) (Finset.sum_congr rfl fun c _ => (sub_smul _ _ _).symm)
  · have k := scaled (f := fun z c => e c (τ u z) - e c z) (turns u u0 us)
    refine (k.weaken (le_of_eq (by ring))).mono fun z => le_of_eq ?_
    rw [← Finset.sum_sub_distrib]
    exact congrArg (fun X : W →L[ℂ] W => ‖X‖ ^ 2 * ‖x z‖ ^ 2) (Finset.sum_congr rfl fun c _ => (sub_smul _ _ _).symm)

#print axioms sum_small
#print axioms sum_small_sq
#print axioms sum_mem
#print axioms sum_meas
#print axioms parts_meas
#print axioms lit_of_parts
end Dipoles
