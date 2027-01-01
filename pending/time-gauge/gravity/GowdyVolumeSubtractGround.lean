import GowdyVolumeSubtractBase
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! # The largest admissible time-dependent scalar subtraction

The lower Rayleigh bound is continuous even in infinite dimension.
In finite dimension it is the lowest eigenvalue and the subtracted
interaction has a unit vector in its kernel at each time. No continuous
choice of eigenvectors is assumed. -/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeFlow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Model E)

def ground (t : ℝ) : ℝ :=
  ⨅ x : {x : E // x ≠ 0}, (⟪A.C t x,x.val⟫_ℂ).re / ‖x.val‖^2

private theorem numerator (t : ℝ) (x : E) :
    (⟪A.C t x,x⟫_ℂ).re = (⟪x,A.C t x⟫_ℂ).re := by
  rw [← inner_conj_symm x (A.C t x),Complex.conj_re]

theorem ground_lower (t : ℝ) (x : E) :
    ground A t * ‖x‖^2 ≤ (⟪x,A.C t x⟫_ℂ).re := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← numerator,← le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))]
  refine ciInf_le ?_ (⟨x,hx⟩ : {x : E // x ≠ 0})
  refine ⟨0,?_⟩
  rintro _ ⟨y,rfl⟩
  exact div_nonneg ((numerator A t y).symm ▸ A.C_pos t y) (sq_nonneg _)

variable [Nontrivial E]

theorem le_ground (t r : ℝ) :
    r ≤ ground A t ↔ ∀ x : E, r * ‖x‖^2 ≤ (⟪x,A.C t x⟫_ℂ).re := by
  constructor
  · intro h x
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (ground_lower A t x)
  intro h
  haveI : Nonempty {x : E // x ≠ 0} := Set.nonempty_coe_sort.mpr (exists_ne 0)
  refine le_ciInf fun x => ?_
  rw [numerator]
  exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr x.property))).mpr (h _)

theorem ground_nonneg (t : ℝ) : 0 ≤ ground A t :=
  (le_ground A t 0).mpr fun x => by simpa only [zero_mul] using A.C_pos t x

private theorem ground_sub (t s : ℝ) :
    ground A t - ground A s ≤ ‖A.C t - A.C s‖ := by
  rw [sub_le_comm,le_ground]
  intro x
  have h : (⟪x,(A.C t - A.C s) x⟫_ℂ).re ≤ ‖x‖ * (‖A.C t - A.C s‖ * ‖x‖) :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((A.C t - A.C s).le_opNorm x) (norm_nonneg x))))
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re] at h
  linarith only [h,ground_lower A t x]

theorem ground_dist (t s : ℝ) : |ground A t - ground A s| ≤ ‖A.C t - A.C s‖ :=
  abs_sub_le_iff.mpr ⟨ground_sub A t s,(ground_sub A s t).trans_eq (norm_sub_rev _ _)⟩

theorem ground_cont : Continuous (ground A) := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp (A.C_cont.tendsto t))
  exact (Real.norm_eq_abs _).le.trans (ground_dist A s t)

/-- Maximal among all admissible cuts in the pointwise order. -/
def optimal : Cut A := ⟨ground A,ground_cont A,ground_lower A⟩

theorem maximal (d : Cut A) (t : ℝ) : d.amount t ≤ (optimal A).amount t :=
  (le_ground A t _).mpr (d.le t)

variable [FiniteDimensional ℂ E]

theorem ground_eigenvalue (t : ℝ) :
    Module.End.HasEigenvalue (A.C t).toLinearMap (ground A t : ℂ) :=
  (A.C_sa t).isSymmetric.hasEigenvalue_iInf_of_finiteDimensional

theorem ground_vector (t : ℝ) : ∃ x : E, ‖x‖ = 1 ∧ A.C t x = (ground A t : ℂ) • x := by
  obtain ⟨u,hu⟩ := (ground_eigenvalue A t).exists_hasEigenvector
  have he : A.C t u = (ground A t : ℂ) • u := hu.apply_eq_smul
  refine ⟨(‖u‖:ℂ)⁻¹ • u,norm_smul_inv_norm hu.2,?_⟩
  rw [map_smul,he,smul_comm]

theorem zero_mode (t : ℝ) : ∃ x : E, ‖x‖ = 1 ∧ (optimal A).model.C t x = 0 := by
  obtain ⟨x,hx,he⟩ := ground_vector A t
  refine ⟨x,hx,?_⟩
  change (A.C t - ground A t • (1 : E →L[ℂ] E)) x = 0
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,he,Complex.coe_smul,sub_self]

#print axioms ground
#print axioms ground_lower
#print axioms le_ground
#print axioms ground_nonneg
#print axioms ground_dist
#print axioms ground_cont
#print axioms optimal
#print axioms maximal
#print axioms ground_eigenvalue
#print axioms ground_vector
#print axioms zero_mode

end ADM.Gowdy.VolumeSubtract
