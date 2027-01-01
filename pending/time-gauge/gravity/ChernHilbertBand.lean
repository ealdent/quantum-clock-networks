import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Algebra.Polynomial.Roots

/-! # Polynomial realization on an arbitrary compact subset of the real line

The measure can have gaps in its support. A nonzero diffuse measure
detects every nonzero polynomial because polynomial zero sets are finite.
-/
noncomputable section
namespace ADM.Quantum.Chern.Hilbert
open MeasureTheory Set Filter
open scoped Polynomial

abbrev Space {K : Set ℝ} (μ : Measure K) := Lp ℂ 2 μ

/-- Unnormalized Lebesgue measure on an interval. -/
def interval (a b : ℝ) : Measure (Icc a b) := volume.comap Subtype.val

theorem interval_total (a b : ℝ) :
    interval a b univ = ENNReal.ofReal (b-a) := by
  rw [interval,(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    image_univ, Subtype.range_coe,Real.volume_Icc]

instance interval_finite (a b : ℝ) : IsFiniteMeasure (interval a b) :=
  ⟨by rw [interval_total]; exact ENNReal.ofReal_lt_top⟩

instance interval_diffuse (a b : ℝ) : NoAtoms (interval a b) :=
  ⟨fun x => by rw [interval,(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      image_singleton, measure_singleton]⟩

theorem interval_nonzero {a b : ℝ} (h : a < b) : NeZero (interval a b) :=
  ⟨fun e => (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' (by rw [← interval_total,e]; rfl)⟩

def coordinate (K : Set ℝ) : C(K,ℂ) :=
  ⟨fun x => ((x : ℝ) : ℂ),Complex.continuous_ofReal.comp continuous_subtype_val⟩

@[simp] theorem coordinate_apply (K : Set ℝ) (x : K) : coordinate K x = ((x : ℝ) : ℂ) := rfl

@[simp] theorem star_coordinate (K : Set ℝ) : star (coordinate K) = coordinate K := by
  ext x
  simp

theorem coordinate_injective (K : Set ℝ) : Function.Injective (coordinate K) :=
  fun _ _ h => Subtype.ext (Complex.ofReal_injective h)

variable {K : Set ℝ} [CompactSpace K] (μ : Measure K) [IsFiniteMeasure μ]

def realize : ℂ[X] →ₗ[ℂ] Space μ :=
  (ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp (Polynomial.aeval (coordinate K)).toLinearMap

theorem realize_ae (P : ℂ[X]) :
    ⇑(realize μ P) =ᵐ[μ] fun x => P.eval (coordinate K x) := by
  refine (ContinuousMap.coeFn_toLp μ (Polynomial.aeval (coordinate K) P) (p := 2) (𝕜 := ℂ)).trans ?_
  refine Eventually.of_forall fun x => ?_
  have h := Polynomial.aeval_algHom_apply (ContinuousMap.evalAlgHom ℂ ℂ x) (coordinate K) P
  rw [Polynomial.coe_aeval_eq_eval] at h
  exact h.symm

theorem realize_dense : DenseRange (realize μ) := by
  have hp : DenseRange (ContinuousMap.toLp 2 μ ℂ (E := ℂ)) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)
  refine hp.comp (f := Polynomial.aeval (R := ℂ) (coordinate K)) ?_
    (ContinuousMap.toLp 2 μ ℂ).continuous
  let A := StarAlgebra.adjoin ℂ {coordinate K}
  have sep : A.SeparatesPoints := by
    intro x y h
    exact ⟨coordinate K,⟨coordinate K,StarAlgebra.subset_adjoin ℂ _
      (mem_singleton _),rfl⟩,fun e => h (coordinate_injective K e)⟩
  have ht := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep
  have hr : range (Polynomial.aeval (R := ℂ) (coordinate K)) = (A : Set C(K,ℂ)) := by
    change _ = (A.toSubalgebra : Set C(K,ℂ))
    rw [show A.toSubalgebra = Algebra.adjoin ℂ {coordinate K} by
      simp [A,StarAlgebra.adjoin_toSubalgebra,Set.star_singleton],Algebra.adjoin_singleton_eq_range_aeval]
    rfl
  rw [DenseRange,hr,dense_iff_closure_eq]
  change (A.topologicalClosure : Set C(K,ℂ)) = _
  rw [ht]
  rfl

theorem realize_injective [NoAtoms μ] [NeZero μ] : Function.Injective (realize μ) := by
  refine (injective_iff_map_eq_zero (realize μ)).mpr ?_
  intro p hp
  by_contra hne
  have fin := (Polynomial.finite_setOf_isRoot hne).preimage (coordinate_injective K).injOn
  have thin : ∀ᵐ x ∂μ, p.eval (coordinate K x) ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using fin.measure_zero μ
  have ev := realize_ae μ p
  rw [hp] at ev
  obtain ⟨x,hx,hz,hn⟩ := (ev.and ((Lp.coeFn_zero ℂ 2 μ).and thin)).exists
  exact hn (hx.symm.trans hz)

theorem nontrivial [NoAtoms μ] [NeZero μ] : Nontrivial (Space μ) :=
  ⟨realize μ 1, realize μ 0, (realize_injective μ).ne one_ne_zero⟩

#print axioms interval_nonzero
#print axioms realize_ae
#print axioms realize_dense
#print axioms realize_injective
#print axioms nontrivial
end ADM.Quantum.Chern.Hilbert
