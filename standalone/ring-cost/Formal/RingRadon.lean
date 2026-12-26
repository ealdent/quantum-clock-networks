import Formal.RingImplementation
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
Finite-dimensional positive matrix measures admit positive integrable
densities with respect to their own trace. No atom assumption or
choice of a dominating measure is needed.
-/
noncomputable section
namespace RingRadon
open MeasureTheory RingGram RingTrace RingImplementation
open scoped ComplexOrder MatrixOrder

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {D : Type} [Fintype D]

/-- Test membership by taking the average on the preimage of a small ball.
Only closedness and invariance under positive rescaling are needed. -/
theorem support_test {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → V} (mf : Measurable f) (hf : Integrable f μ)
    {C : Set V} (closed : IsClosed C)
    (scale : ∀ r : ℝ, 0 < r → ∀ v ∈ C, r • v ∈ C)
    (test : ∀ s : Set Ω, MeasurableSet s → (∫ x in s, f x ∂μ) ∈ C) :
    ∀ᵐ x ∂μ, f x ∈ C := by
  apply ae_of_ae_map (p := fun y => y ∈ C) mf.aemeasurable
  filter_upwards [Measure.support_mem_ae (μ := μ.map f)] with y hy
  by_contra bad
  obtain ⟨r,hr,avoid⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds bad)
  let s := f ⁻¹' Metric.ball y (r/2)
  have h : 0 < μ.map f (Metric.ball y (r/2)) :=
    (Measure.mem_support_iff_forall y).mp hy _ (Metric.ball_mem_nhds _ (by positivity))
  rw [Measure.map_apply mf Metric.isOpen_ball.measurableSet] at h
  have pos : 0 < μ.real s := ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  have norm : ‖∫ x in s, f x - y ∂μ‖ ≤ r/2 * μ.real s := by
    apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    intro x hx
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hx).le
  rw [integral_sub hf.integrableOn (integrable_const y),setIntegral_const] at norm
  apply avoid (a := (μ.real s)⁻¹ • ∫ x in s, f x ∂μ) _
    (scale _ (inv_pos.mpr pos) _ (test s (mf Metric.isOpen_ball.measurableSet)))
  rw [Metric.mem_ball,dist_eq_norm,
    show (μ.real s)⁻¹ • (∫ x in s, f x ∂μ) - y =
        (μ.real s)⁻¹ • ((∫ x in s, f x ∂μ) - μ.real s • y) by
      rw [smul_sub,inv_smul_smul₀ pos.ne'],norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le)]
  exact (inv_mul_le_iff₀ pos).mpr (by rwa [mul_comm]) |>.trans_lt (by linarith : r/2 < r)

structure PositiveMeasure (Ω : Type u) [MeasurableSpace Ω] (D : Type) [Fintype D] where
  coord : D → D → ComplexMeasure Ω
  positive : ∀ s : Set Ω, MeasurableSet s →
    (Matrix.of fun i j => coord i j s).PosSemidef

namespace PositiveMeasure

variable (Q : PositiveMeasure Ω D)

def value (s : Set Ω) : Mat D := Matrix.of fun i j => Q.coord i j s

def diagonal : SignedMeasure Ω := ∑ i, (Q.coord i i).re

theorem diagonal_apply (s : Set Ω) : Q.diagonal s = tr (Q.value s) := by
  let ev : SignedMeasure Ω →+ ℝ := {
    toFun := fun v => v s
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  change ev (∑ i, (Q.coord i i).re) = _
  rw [map_sum,tr,Matrix.trace,Complex.re_sum]
  rfl

theorem diag_pos : 0 ≤[Set.univ] Q.diagonal := by
  apply (VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ).mpr
  intro s hs _
  rw [diagonal_apply]
  exact trace_nonneg (Q.positive s hs)

def law : Measure Ω := Q.diagonal.toMeasureOfZeroLE _ MeasurableSet.univ Q.diag_pos

instance : IsFiniteMeasure Q.law := by unfold law; infer_instance

theorem law_apply {s : Set Ω} (hs : MeasurableSet s) : Q.law.real s = tr (Q.value s) := by
  rw [law,SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ hs,Set.univ_inter,diagonal_apply]

theorem null {s : Set Ω} (hs : MeasurableSet s) (h : Q.law.toENNRealVectorMeasure s = 0)
    (i j : D) : Q.coord i j s = 0 := by
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at h
  have z : Q.value s = 0 := trace_null (Q.positive s hs)
    (by rw [← law_apply Q hs,Measure.real,h,ENNReal.toReal_zero])
  exact congrArg (fun A : Mat D => A i j) z

def raw (x : Ω) : Entries D := fun i j => (Q.coord i j).rnDeriv Q.law x

theorem measurable : Measurable Q.raw := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  let c := Q.coord i j
  have h := (c.re.measurable_rnDeriv Q.law).complex_ofReal.add
    ((c.im.measurable_rnDeriv Q.law).complex_ofReal.mul_const Complex.I)
  convert h using 1
  funext x
  apply Complex.ext <;> simp [raw,ComplexMeasure.rnDeriv,c]

theorem integrable : Integrable Q.raw Q.law :=
  integrable_pi_iff.mpr fun i => integrable_pi_iff.mpr fun j =>
    ComplexMeasure.integrable_rnDeriv (Q.coord i j) Q.law

theorem recover {s : Set Ω} (hs : MeasurableSet s) :
    (∫ x in s, Q.raw x ∂Q.law) = entries (Q.value s) := by
  funext i j
  have h : Integrable Q.raw (Q.law.restrict s) := Q.integrable.integrableOn
  rw [eval_integral h.eval,eval_integral (h.eval i).eval]
  let c := Q.coord i j
  change (∫ x in s, c.rnDeriv Q.law x ∂Q.law) = c s
  have ac (t : SignedMeasure Ω) (ht : ∀ u, c u = 0 → t u = 0) :
      (∫ x in s, t.rnDeriv Q.law x ∂Q.law) = t s := by
    have eq := t.withDensityᵥ_rnDeriv_eq Q.law (VectorMeasure.AbsolutelyContinuous.mk
      (fun _ hu z => ht _ (Q.null hu z i j)))
    rw [← withDensityᵥ_apply (t.integrable_rnDeriv _) hs,eq]
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re,← integral_re (c.integrable_rnDeriv Q.law).integrableOn]
    exact ac c.re (fun u z => show (c u).re = 0 by rw [z,Complex.zero_re])
  · rw [← RCLike.im_eq_complex_im,← integral_im (c.integrable_rnDeriv Q.law).integrableOn]
    exact ac c.im (fun u z => show (c u).im = 0 by rw [z,Complex.zero_im])

end PositiveMeasure

def cone (D : Type) [Fintype D] := {f : Entries D | (Matrix.of f).PosSemidef}

theorem closed : IsClosed (cone D) := by
  unfold cone Matrix.PosSemidef Matrix.IsHermitian
  rw [Set.setOf_and]
  apply IsClosed.inter
  · have h : Continuous (Matrix.of : Entries D → Mat D) := continuous_id
    exact isClosed_eq h.matrix_conjTranspose h
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_le continuous_const
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply]
  fun_prop

theorem PositiveMeasure.psd (Q : PositiveMeasure Ω D) :
    ∀ᵐ x ∂Q.law, Q.raw x ∈ cone D := by
  apply support_test Q.measurable Q.integrable closed
  · intro r hr f hf
    exact (show (Matrix.of f).PosSemidef from hf).smul hr.le
  intro s hs
  rw [Q.recover hs]
  exact Q.positive s hs

end RingRadon
