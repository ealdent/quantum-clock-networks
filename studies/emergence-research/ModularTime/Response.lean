import ModularTime.Probes
import Mathlib.Analysis.Complex.RealDeriv

/-! Derivatives of phase vectors and mixed linear probes, with
dates and frequency both allowed to move. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J]

theorem vector_smooth : ContDiff ℝ 2 (vector (J := J)) := by
  unfold vector turn phase
  simp only [← Complex.ofRealCLM_apply]
  fun_prop

theorem sample_smooth : ContDiff ℝ 2 (sample (J := J)) := by
  have e : sample (J := J) = fun z i j => turn (z.2*(z.1 i-z.1 j)) := by
    funext z i j
    exact difference _ _ _ _
  rw [e]
  simp only [turn,phase,← Complex.ofRealCLM_apply]
  fun_prop

def tangent (z : Port J) : (J → ℝ) →L[ℝ] (J → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    ((2*(π:ℂ)*Complex.I) * vector z j) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))

omit [Fintype J] in
theorem tangent_apply (z : Port J) (r : J → ℝ) (j : J) :
    tangent z r j = 2*π*Complex.I * vector z j * r j := by simp [tangent]

theorem velocity (z v : Port J) :
    fderiv ℝ vector z v = tangent z (z.2 • v.1 + v.2 • z.1) := by
  have path : HasDerivAt (fun t : ℝ => z+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have step : HasFDerivAt vector (fderiv ℝ vector z) (z+(0:ℝ) • v) := by
    simpa using (vector_smooth.differentiable (by norm_num) z).hasFDerivAt
  have h := step.comp_hasDerivAt (0:ℝ) path
  funext j
  let P : (J → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
  have k := P.hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  have aux (s r : ℝ) : HasDerivAt (fun x : ℝ => s+x*r) r 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const r).const_add s)
  have e := (((((aux z.2 v.2).mul (aux (z.1 j) (v.1 j))).const_mul (2*π)).ofReal_comp).mul_const
    Complex.I).cexp
  have p := k.unique (show HasDerivAt (P ∘ fun t : ℝ => vector (z+t • v)) _ 0 from e)
  rw [tangent_apply]
  refine p.trans ?_
  simp [vector,turn,phase]
  ring

def probe (B : Projection J) (a : J → ℂ) : Cloud J →L[ℝ] (J → ℂ) :=
  (B.comp (column a)).restrictScalars ℝ

theorem probe_apply (B : Projection J) (a : J → ℂ) (z : Port J) :
    probe B a (sample z) = conj (dot a (vector z)) • B (vector z) := by
  change B (column a (sample z)) = _
  rw [column_sample,map_smul]

theorem response (B : Projection J) (a : J → ℂ) {z : Port J}
    (h : B (vector z) = 0) (v : Port J) :
    probe B a (fderiv ℝ sample z v) =
      conj (dot a (vector z)) • B (tangent z (z.2 • v.1 + v.2 • z.1)) := by
  let L := (Complex.conjCLE.toContinuousLinearMap.comp ((dot a).restrictScalars ℝ))
  have d := (vector_smooth.differentiable (by norm_num) z).hasFDerivAt
  have u := (L.hasFDerivAt.comp z d).smul ((B.restrictScalars ℝ).hasFDerivAt.comp z d)
  have p := (probe B a).hasFDerivAt.comp z
    (sample_smooth.differentiable (by norm_num) z).hasFDerivAt
  have eq : probe B a ∘ sample = fun y => L (vector y) • B (vector y) :=
    funext (probe_apply B a)
  rw [eq] at p
  have e := DFunLike.congr_fun (p.unique u) v
  simpa [L,velocity,h] using e

end
end ModularTime.Comparison
