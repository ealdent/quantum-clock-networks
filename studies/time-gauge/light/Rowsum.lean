import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/- **A sum over functions that are apart.** There are countably many functions `u i`, each with the mean square one, and each two of them with the overlap zero. Each function has a vector `c i` as its coefficient, and the squares of these vectors have a finite sum. Then the function `x = ∑ u i • c i` has the same sum of squares (`row_norm`), and the mean of every quantity `B` in it is the sum of the means in the vectors `c i` (`row_mean`). -/
namespace Rowsum
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {I : Type*} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Functions with the mean square one, and each two with the overlap zero. -/
structure Apart (μ : Measure Ω) (u : I → Ω → ℂ) : Prop where
  small : ∀ i, MemLp (u i) 2 μ
  own : ∀ i, ∫ z, conj (u i z) * u i z ∂μ = 1
  other : ∀ i j, i ≠ j → ∫ z, conj (u i z) * u j z ∂μ = 0

variable {u : I → Ω → ℂ}

theorem Apart.spread (h : Apart μ u) (i : I) (c : W) : MemLp (fun z => u i z • c) 2 μ :=
  ((h.small i).const_smul ‖c‖).of_le ((h.small i).aestronglyMeasurable.smul_const c) (Eventually.of_forall fun z => by rw [Pi.smul_apply, norm_smul, norm_smul, norm_norm, mul_comm])

theorem Apart.pair (h : Apart μ u) (i j : I) (c d : W) : ⟪(h.spread i c).toLp, (h.spread j d).toLp⟫_ℂ = (∫ z, conj (u i z) * u j z ∂μ) * ⟪c, d⟫_ℂ := by
  rw [L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [(h.spread i c).coeFn_toLp, (h.spread j d).coeFn_toLp] with z hz hz'
  rw [hz, hz', inner_smul_left, inner_smul_right, mul_assoc]

/-- The vector `c` spread out with the function `u i`. -/
noncomputable def Apart.lay (h : Apart μ u) (i : I) : W →ₗᵢ[ℂ] Lp W 2 μ where
  toFun c := (h.spread i c).toLp
  map_add' c d := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => smul_add _ _ _)
  map_smul' r c := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => smul_comm _ _ _)
  norm_map' c := by
    have k := h.pair i i c c
    rw [h.own, one_mul, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at k
    have k' : ‖(h.spread i c).toLp‖ ^ 2 = ‖c‖ ^ 2 := by exact_mod_cast k
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp k'

theorem Apart.family (h : Apart μ u) : OrthogonalFamily ℂ (fun _ : I => W) (h.lay (W := W)) := fun i j ne c d => by
  show ⟪(h.spread i c).toLp, (h.spread j d).toLp⟫_ℂ = 0
  rw [h.pair, h.other i j ne, zero_mul]

variable [CompleteSpace W]

/-- The sum of all, as a vector in the space of functions. -/
theorem Apart.adds (h : Apart μ u) {c : I → W} (hc : Summable fun i => ‖c i‖ ^ 2) : Summable fun i => h.lay i (c i) := (h.family.summable_iff_norm_sq_summable c).mpr hc

/-- The sum in the space of functions is the sum at almost every point. -/
theorem Apart.agrees [Countable I] (h : Apart μ u) {c : I → W} (hc : Summable fun i => ‖c i‖ ^ 2) {x : Ω → W} (hx : ∀ᵐ z ∂μ, HasSum (fun i => u i z • c i) (x z)) : (∑' i, h.lay i (c i) : Lp W 2 μ) =ᵐ[μ] x := by
  classical
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset I))
  have lim : Tendsto (fun n => ∑ i ∈ s n, h.lay i (c i)) atTop (𝓝 (∑' i, h.lay i (c i))) := (h.adds hc).hasSum.comp hs
  obtain ⟨q, hq, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  have part : ∀ n, (∑ i ∈ s n, h.lay i (c i) : Lp W 2 μ) =ᵐ[μ] fun z => ∑ i ∈ s n, u i z • c i := fun n => by
    generalize s n = t
    induction t using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero W 2 μ] with z hz
      rw [Finset.sum_empty, hz, Finset.sum_empty, Pi.zero_apply]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (h.lay a (c a)) (∑ i ∈ t, h.lay i (c i)), ih, (h.spread a (c a)).coeFn_toLp] with z h1 h2 h3
      rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]
      congr 1
  filter_upwards [hsub, hx, ae_all_iff.mpr part] with z h1 h2 h3
  refine tendsto_nhds_unique h1 ?_
  simp only [h3]
  exact (h2.comp hs).comp hq.tendsto_atTop

theorem Apart.inside [Countable I] (h : Apart μ u) {c : I → W} (hc : Summable fun i => ‖c i‖ ^ 2) {x : Ω → W} (hx : ∀ᵐ z ∂μ, HasSum (fun i => u i z • c i) (x z)) : MemLp x 2 μ := (Lp.memLp _).ae_eq (h.agrees hc hx)

/-- **The overlap of two such sums** is the sum of the overlaps of the coefficients. -/
theorem row_overlap [Countable I] (h : Apart μ u) {c d : I → W} (hc : Summable fun i => ‖c i‖ ^ 2) (hd : Summable fun i => ‖d i‖ ^ 2) {x y : Ω → W} (hx : ∀ᵐ z ∂μ, HasSum (fun i => u i z • c i) (x z)) (hy : ∀ᵐ z ∂μ, HasSum (fun i => u i z • d i) (y z)) :
    HasSum (fun i => ⟪c i, d i⟫_ℂ) (∫ z, ⟪x z, y z⟫_ℂ ∂μ) := by
  have e : ∫ z, ⟪x z, y z⟫_ℂ ∂μ = ⟪(∑' i, h.lay i (c i) : Lp W 2 μ), ∑' i, h.lay i (d i)⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h.agrees hc hx, h.agrees hd hy] with z h1 h2
    rw [h1, h2]
  rw [e]
  have a := (h.adds hc).hasSum.mapL (innerSL ℂ (∑' i, h.lay i (d i) : Lp W 2 μ))
  have b := (Complex.hasSum_conj'.mpr a)
  have one : ∀ i, ⟪h.lay i (c i), ∑' j, h.lay j (d j)⟫_ℂ = ⟪c i, d i⟫_ℂ := fun i => by
    have k := (h.adds hd).hasSum.mapL (innerSL ℂ (h.lay i (c i)))
    have k' : HasSum (fun j => ⟪h.lay i (c i), h.lay j (d j)⟫_ℂ) ⟪h.lay i (c i), h.lay i (d i)⟫_ℂ := hasSum_single i fun j ne => h.family ne.symm _ _
    rw [show ⟪h.lay i (c i), ∑' j, h.lay j (d j)⟫_ℂ = ⟪h.lay i (c i), h.lay i (d i)⟫_ℂ from k.unique k', LinearIsometry.inner_map_map]
  simpa only [innerSL_apply, inner_conj_symm, one] using b

/-- **The sum of squares.** -/
theorem row_norm [Countable I] (h : Apart μ u) {c : I → W} (hc : Summable fun i => ‖c i‖ ^ 2) {x : Ω → W} (hx : ∀ᵐ z ∂μ, HasSum (fun i => u i z • c i) (x z)) : ∫ z, ‖x z‖ ^ 2 ∂μ = ∑' i, ‖c i‖ ^ 2 := by
  have own : ∀ w : W, ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w => by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  have k := row_overlap h hc hc hx hx
  simp only [own] at k
  have e := integral_ofReal (μ := μ) (𝕜 := ℂ) (f := fun z => ‖x z‖ ^ 2)
  rw [show (∫ z, ((‖x z‖ ^ 2 : ℝ) : ℂ) ∂μ) = ((∫ z, ‖x z‖ ^ 2 ∂μ : ℝ) : ℂ) from e] at k
  exact (Complex.hasSum_ofReal.mp k).tsum_eq.symm

#print axioms Apart.spread
#print axioms Apart.pair
#print axioms Apart.family
#print axioms Apart.adds
#print axioms Apart.agrees
#print axioms Apart.inside
#print axioms row_overlap
#print axioms row_norm
end Rowsum
