import ModularTime.BackStrong

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem probe_line (x : H) {v : ℝ → H} (hv : AnalyticLine v) :
    AnalyticLine (fun t => ⟪x,v t⟫_ℂ) :=
  (((innerSL ℂ x).restrictScalars ℝ).analyticOnNhd univ).comp hv (mapsTo_univ _ _)

variable [FiniteDimensional ℂ H]
theorem matrix_line (P : ℝ → H →ₗ[ℂ] H) (a : ∀ x, AnalyticLine (fun t => P t x))
    {s : ℝ → ℝ} (hs : AnalyticLine s) {v : ℝ → H} (hv : AnalyticLine v) :
    AnalyticLine (fun t => P (s t) (v t)) := by
  let e := stdOrthonormalBasis ℂ H
  let f := fun i t => ⟪e i,v t⟫_ℂ • P (s t) (e i)
  have h (i) : AnalyticLine (f i) :=
    (probe_line (e i) hv).smul ((a (e i)).comp hs (mapsTo_univ _ _))
  have eq : (fun t => P (s t) (v t)) = ∑ i, f i := by
    funext t
    have r := congrArg (P (s t)) (e.sum_repr (v t))
    simpa only [Finset.sum_apply,f,map_sum,map_smul,e.repr_apply_apply] using r.symm
  rw [eq]
  exact Finset.analyticOnNhd_sum _ (fun i _ => h i)

theorem detector_line {A : Detector H} (a : ∀ x, AnalyticLine (fun t => A.P t x)) (m : ℕ) :
    Regular A.amp m := by
  have e (r : Path) (v : ℝ → H) (hv : AnalyticLine v) :
      AnalyticLine (fun t => A.run (atTime r t) (v t)) := by
    induction r generalizing v with
    | nil => exact hv
    | cons y r ih =>
      exact ih _ (matrix_line A.P a (s:=fun t => y.1 + t*(y.2-y.1))
        (analyticOnNhd_const.add (analyticOnNhd_id.mul analyticOnNhd_const)) hv)
  intro p _
  exact probe_line A.g (e p (fun _ => A.g) analyticOnNhd_const)

end ModularTime.ReturnTest

