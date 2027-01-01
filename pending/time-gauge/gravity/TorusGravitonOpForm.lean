import TorusGravitonOpRaise

/-! # The anti-Wick pair quadratic on a matrix-unit image -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (law analyze)
open Fluct (rise)

private theorem form_bound (k t : ℝ) (w y : ℂ) :
    |form k t w y| ≤ (|A k t| + |B k t|) * (‖w‖^2 + ‖y‖^2) := by
  have h : |2 * (w*y).re| ≤ ‖w‖^2 + ‖y‖^2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have he := Complex.abs_re_le_norm (w*y)
    rw [norm_mul] at he
    nlinarith only [he,sq_nonneg (‖w‖ - ‖y‖)]
  unfold form
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖w‖^2 + ‖y‖^2),add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (abs_nonneg _))

private theorem form_mem (i : Site) (k t : ℝ) (n m : ℕ) (y : Space) :
    MemLp (fun z => (form k t (z (left i)) (z (right i)):ℂ) * analyze AllMode (E i n m y) z)
      2 (law AllMode) := by
  have hq : Measurable (fun z : AllMode → ℂ => (form k t (z (left i)) (z (right i)):ℂ)) := by
    unfold form
    fun_prop
  have hl := (Lp.memLp (analyze AllMode (block i (n+2) n m y))).norm
  have hr := (Lp.memLp (analyze AllMode (block i n (n+2) m y))).norm
  apply (hl.add hr).of_le_mul (c:=(|A k t| + |B k t|) * rise n 2)
    (hq.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
  filter_upwards [E_raise_left_norm i n m 2 y,E_raise_right_norm i n m 2 y] with z hu hv
  rw [Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,Pi.add_apply,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_right (form_bound _ _ _ _) (norm_nonneg _)).trans_eq ?_
  rw [mul_assoc,add_mul (‖z (left i)‖^2),hu,hv,← mul_add,mul_assoc]

/-- Multiply only after projecting the two output occupations to the fixed level n.
The quadratic does not need to act on an unrestricted Fock vector. -/
def formImage (i : Site) (k t : ℝ) (n m : ℕ) (y : Space) : Space :=
  (analyze AllMode).toContinuousLinearMap.adjoint ((form_mem i k t n m y).toLp _)

theorem formImage_form (i : Site) (k t : ℝ) (n m : ℕ) (x y : Space) :
    ⟪x,formImage i k t n m y⟫_ℂ =
      ∫ z, conj (analyze AllMode x z) * (form k t (z (left i)) (z (right i)):ℂ) *
        analyze AllMode (E i n m y) z ∂law AllMode := by
  rw [formImage,ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(form_mem i k t n m y).coeFn_toLp] with z he
  rw [he,RCLike.inner_apply',mul_assoc]

theorem formImage_integrable (i : Site) (k t : ℝ) (n m : ℕ) (x y : Space) :
    Integrable (fun z => conj (analyze AllMode x z) *
      (form k t (z (left i)) (z (right i)):ℂ) * analyze AllMode (E i n m y) z) (law AllMode) := by
  refine (L2.integrable_inner (𝕜:=ℂ) (analyze AllMode x) ((form_mem i k t n m y).toLp _)).congr ?_
  filter_upwards [(form_mem i k t n m y).coeFn_toLp] with z he
  rw [he,RCLike.inner_apply',mul_assoc]

#print axioms formImage_form
#print axioms formImage_integrable

end ADM.Quantum.Osgood.Pair
