import ShearGeometry
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! # Singular predictions imply orthogonal preparations for a common POVM
Only the laws at unit vectors and their representation by common
sesquilinear event forms are needed. Positivity and the upper bound for
the real quadratic forms follow from the probability laws themselves.
-/

noncomputable section
namespace ADM.Quantum.Shear
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
attribute [local instance] VolumeLaw.cylinders
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 210000

abbrev Form (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H →ₛₗ[starRingEnd ℂ] H →ₗ[ℂ] ℂ

/-- A weak description of a common normalized measurement. Its law away
from unit vectors is unused. Countable additivity is part of each law. -/
structure POVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  law : H → Measure Q
  probability : ∀ x, ‖x‖ = 1 → IsProbabilityMeasure (law x)
  event : ∀ S, MeasurableSet S → ∃ F : Form H,
    ∀ x, ‖x‖ = 1 → (F x x).re = (law x S).toReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def matrixForm (A : H →ₗ[ℂ] H) : Form H where
  toFun x := (innerSL ℂ x).toLinearMap.comp A
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact inner_add_left x y (A z)
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    exact inner_smul_left x (A z) a

/-- In particular ordinary bounded event operators fit this interface,
including effects that are not projections. -/
def POVM.ofOperators (law : H → Measure Q)
    (probability : ∀ x, ‖x‖ = 1 → IsProbabilityMeasure (law x))
    (events : ∀ S, MeasurableSet S → ∃ A : H →L[ℂ] H,
      ∀ x, ‖x‖ = 1 → (⟪x,A x⟫_ℂ).re = (law x S).toReal) : POVM H where
  law := law
  probability := probability
  event S hS := by
    obtain ⟨A,hA⟩ := events S hS
    exact ⟨matrixForm A.toLinearMap,hA⟩

def Effect (F : Form H) := ∀ x, 0 ≤ (F x x).re ∧ (F x x).re ≤ ‖x‖^2

theorem form_scale (F : Form H) (a : ℂ) (x : H) :
    (F (a • x) (a • x)).re = ‖a‖^2 * (F x x).re := by
  rw [map_smulₛₗ F,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    Complex.conj_mul',← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem POVM.effect (M : POVM H) {S : Set Q} {F : Form H}
    (h : ∀ x, ‖x‖ = 1 → (F x x).re = (M.law x S).toReal) : Effect F := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  let y := ((‖x‖:ℂ)⁻¹) • x
  have hy : ‖y‖ = 1 := by
    rw [show y = _ from rfl,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hn,inv_mul_cancel₀ hn.ne']
  haveI := M.probability y hy
  have hm : (M.law y S).toReal ≤ 1 := by
    have e := measure_mono (μ:=M.law y) (subset_univ S)
    rw [measure_univ] at e
    exact (ENNReal.toReal_mono ENNReal.one_ne_top e).trans_eq ENNReal.toReal_one
  have he : (F x x).re = ‖x‖^2 * (M.law y S).toReal := by
    have hk := form_scale F (‖x‖:ℂ) y
    rw [h y hy,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,show (‖x‖:ℂ) • y = x from
      smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hn.ne') _] at hk
    exact hk
  rw [he]
  exact ⟨mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg,
    mul_le_of_le_one_right (sq_nonneg _) hm⟩

private theorem real_null (F : Form H) (h : ∀ z, 0 ≤ (F z z).re) (x y : H)
    (hx : (F x x).re = 0) : (F x y).re + (F y x).re = 0 := by
  let b := (F x y).re + (F y x).re
  have k (t : ℝ) : 0 ≤ (F y y).re + t*b := by
    have p := h (y + (t:ℂ) • x)
    simp only [map_add,LinearMap.add_apply,LinearMap.smul_apply,map_smulₛₗ F,map_smul,
      smul_eq_mul,Complex.add_re,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,hx] at p
    unfold b
    linarith
  change b = 0
  by_contra hb
  have a := k ((-(F y y).re-1)/b)
  rw [div_mul_cancel₀ _ hb] at a
  linarith

private theorem real_perfect {F : Form H} (hf : Effect F) {x y : H}
    (hx : (F x x).re = 0) (hy : (F y y).re = ‖y‖^2) : (⟪x,y⟫_ℂ).re = 0 := by
  let G := matrixForm (LinearMap.id (R:=ℂ) (M:=H)) - F
  have he (v w : H) : (G v w).re = (⟪v,w⟫_ℂ).re - (F v w).re := rfl
  have hn (v : H) : (G v v).re = ‖v‖^2 - (F v v).re := by
    have hv : ⟪v,v⟫_ℂ = (‖v‖:ℂ)^2 := inner_self_eq_norm_sq_to_K v
    rw [he,hv,← Complex.ofReal_pow,Complex.ofReal_re]
  have hg (v : H) : 0 ≤ (G v v).re := by rw [hn,sub_nonneg]; exact (hf v).2
  have a := real_null F (fun z => (hf z).1) x y hx
  have b := real_null G hg y x (by rw [hn,hy,sub_self])
  have hr : (⟪y,x⟫_ℂ).re = (⟪x,y⟫_ℂ).re := by rw [← inner_conj_symm,Complex.conj_re]
  rw [he,he,hr] at b
  linarith

theorem perfect {F : Form H} (hf : Effect F) {x y : H}
    (hx : (F x x).re = 0) (hy : (F y y).re = ‖y‖^2) : ⟪x,y⟫_ℂ = 0 := by
  have hr := real_perfect hf hx hy
  have hi := real_perfect hf hx (y:=Complex.I • y) (by
    rw [form_scale,hy,norm_smul,mul_pow])
  rw [inner_smul_right,Complex.I_mul_re] at hi
  exact Complex.ext hr (neg_eq_zero.mp hi)

theorem POVM.orthogonal (M : POVM H) {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hs : (M.law x).MutuallySingular (M.law y)) : ⟪x,y⟫_ℂ = 0 := by
  obtain ⟨S,hS,hxS,hyS⟩ := hs
  obtain ⟨F,hF⟩ := M.event S hS
  haveI := M.probability y hy
  apply perfect (M.effect hF)
  · rw [hF x hx,hxS,ENNReal.toReal_zero]
  · rw [hF y hy,measure_of_measure_compl_eq_zero hyS,measure_univ,
      ENNReal.toReal_one,hy,one_pow]

#print axioms POVM.ofOperators
#print axioms POVM.effect
#print axioms perfect
#print axioms POVM.orthogonal
end ADM.Quantum.Shear
