import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# A chosen negative energy band

The measure is a free input. Atomlessness and nonzero mass suffice
to detect every nonzero polynomial. Full support is unnecessary here.
-/

noncomputable section
namespace DustEnergy
open MeasureTheory Set Filter
open scoped Polynomial InnerProductSpace

structure Band where
  lo : ℝ
  hi : ℝ
  ordered : lo < hi
  negative : hi < 0
  μ : Measure (Icc lo hi)
  finite : IsFiniteMeasure μ
  diffuse : NoAtoms μ
  nonzero : μ univ ≠ 0

attribute [instance] Band.finite Band.diffuse

namespace Band

private theorem volume_total (a b : ℝ) :
    (volume.comap (Subtype.val : Icc a b → ℝ)) univ = ENNReal.ofReal (b - a) := by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    image_univ, Subtype.range_coe, Real.volume_Icc]

/-- The ordinary, unnormalized Lebesgue measure on any strictly negative
    interval of positive length. -/
def lebesgue (a b : ℝ) (hab : a < b) (hb : b < 0) : Band where
  lo := a
  hi := b
  ordered := hab
  negative := hb
  μ := volume.comap Subtype.val
  finite := ⟨by rw [volume_total]; exact ENNReal.ofReal_lt_top⟩
  diffuse := ⟨fun x => by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      image_singleton, measure_singleton]⟩
  nonzero := by rw [volume_total]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

theorem lebesgue_total (a b : ℝ) (hab : a < b) (hb : b < 0) :
    (lebesgue a b hab hb).μ univ = ENNReal.ofReal (b - a) := volume_total _ _

variable (B : Band)
abbrev Point := Icc B.lo B.hi
abbrev Space := Lp ℂ 2 B.μ

instance : NeZero B.μ := ⟨fun h => B.nonzero (by rw [h]; rfl)⟩

def coordinate : C(B.Point, ℂ) :=
  ⟨fun x => ((x : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩

theorem coordinate_injective : Function.Injective B.coordinate := by
  intro x y h
  exact Subtype.ext (Complex.ofReal_injective h)

@[simp] theorem coordinate_apply (x : B.Point) : B.coordinate x = ((x : ℝ) : ℂ) := rfl

@[simp] theorem star_coordinate : star B.coordinate = B.coordinate := by
  ext x
  simp

def put : C(B.Point, ℂ) →L[ℂ] B.Space := ContinuousMap.toLp 2 B.μ ℂ

theorem put_ae (f : C(B.Point, ℂ)) : ⇑(B.put f) =ᵐ[B.μ] ⇑f :=
  ContinuousMap.coeFn_toLp B.μ f

/-- Send a complex polynomial to its class in the Hilbert space. -/
def realize : ℂ[X] →ₗ[ℂ] B.Space :=
  B.put.toLinearMap.comp (Polynomial.aeval B.coordinate).toLinearMap

theorem realize_ae (p : ℂ[X]) :
    ⇑(B.realize p) =ᵐ[B.μ] fun x => p.eval (B.coordinate x) := by
  refine (B.put_ae (Polynomial.aeval B.coordinate p)).trans ?_
  refine Eventually.of_forall fun x => ?_
  have h := Polynomial.aeval_algHom_apply (ContinuousMap.evalAlgHom ℂ ℂ x) B.coordinate p
  rw [Polynomial.coe_aeval_eq_eval] at h
  exact h.symm

theorem realize_injective : Function.Injective B.realize := by
  refine (injective_iff_map_eq_zero B.realize).mpr ?_
  intro p hp
  by_contra hne
  have fin := (Polynomial.finite_setOf_isRoot hne).preimage B.coordinate_injective.injOn
  have thin : ∀ᵐ x ∂B.μ, p.eval (B.coordinate x) ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using fin.measure_zero B.μ
  have ev := B.realize_ae p
  rw [hp] at ev
  obtain ⟨x,hx,hz,hn⟩ := (ev.and ((Lp.coeFn_zero ℂ 2 B.μ).and thin)).exists
  exact hn (hx.symm.trans hz)

#print axioms lebesgue_total
#print axioms coordinate_injective
#print axioms realize_ae
#print axioms realize_injective
end Band
end DustEnergy
