import ModularTime.Missing
import ModularTime.Coordinates

/-! An outer frequency with no tangential ambiguity determines the
schedule perturbation, modulo changes of calibration. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ} {J : Type*} [Fintype J]
  {T : J → ℝ} {o p : J} {F : Sites d → ℝ} {B : Projection J}
  {w : Sites d}

def moving (F : Sites d → ℝ) (T : J → ℝ) :=
  ∀ l, tangent (T,F l) T ∉ hull F T

def sharp (F : Sites d → ℝ) (T : J → ℝ) (w : Sites d) :=
  ∀ v, tangent (T,F w) v ∈ hull F T → ∀ j k, v j = v k

theorem drift_probe (c : cuts B F T) (a : sharp F T w) (b : F w ≠ 0)
    (r : T p-T o ≠ 0) :
    ∃ L : (J → ℂ) →L[ℝ] (J → ℝ), ∀ v : Port J,
      L (B (tangent (T,F w) (F w • v.1 + v.2 • T))) = basisChange T o p v.1 := by
  let D := (B.restrictScalars ℝ).comp (tangent (T,F w))
  have d (x : ℝ) : D (fun _ => x) = 0 := by
    apply (c _).mpr
    have e : tangent (T,F w) (fun _ => x) =
        (2*(π:ℂ)*Complex.I*x) • line F T w := by
      funext i
      simp only [tangent_apply,Pi.smul_apply,smul_eq_mul,vector,line]
      ring
    change tangent (T,F w) (fun _ => x) ∈ hull F T
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))
  obtain ⟨M,h⟩ := factor (T := T) D o p d (fun v e j => a v ((c _).mp e) j o)
  refine ⟨(F w)⁻¹ • M,fun v => ?_⟩
  change (F w)⁻¹ • M (D _) = _
  rw [h,map_add,map_smul,map_smul,scale_free r,smul_zero,add_zero,inv_smul_smul₀ b]

theorem recover_derivative (c : cuts B F T) {a : J → ℂ} (h : singles F T w a)
    {L : (J → ℂ) →L[ℝ] (J → ℝ)}
    (r : ∀ v : Port J, L (B (tangent (T,F w) (F w • v.1 + v.2 • T))) =
      basisChange T o p v.1) (l : Sites d) (v : Port J) :
    L (probe B a (fderiv ℝ sample (T,F l) v)) =
      strength a (sample (T,F l)) • basisChange T o p v.1 := by
  have z : vector (T,F l) = line F T l := rfl
  rw [response B a (show B (vector (T,F l)) = 0 from c.on_line l),strength_sample,z]
  by_cases eq : w = l
  · subst l
    simp only [h.1,map_one,norm_one,one_pow,one_smul]
    exact r v
  simp [h.2 l (Ne.symm eq)]

theorem detect_derivative (c : cuts B F T) (δ : moving F T)
    (l : Sites d) (v : Port J)
    (y : fderiv ℝ (fun t => B (vector t)) (T,F l) v = 0) (z : v.1 = 0) :
    v = 0 := by
  have h := ((B.restrictScalars ℝ).hasFDerivAt.comp (T,F l)
    (vector_smooth.differentiable (by norm_num) (T,F l)).hasFDerivAt).fderiv
  change fderiv ℝ ((B.restrictScalars ℝ) ∘ vector) (T,F l) v = 0 at y
  rw [h,ContinuousLinearMap.comp_apply,velocity,z,smul_zero,zero_add,map_smul,map_smul] at y
  have ne : B (tangent (T,F l) T) ≠ 0 := fun e => δ l ((c _).mp e)
  exact Prod.ext z ((smul_eq_zero.mp y).resolve_right ne)

end
end ModularTime.Comparison
