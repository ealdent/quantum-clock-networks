import TorusOsgoodProduct

/-! # The real bracket in raw complex Gaussian coordinates -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

open AntiWick.Infinite (factorials)
variable [Fintype κ] [DecidableEq κ]

open AntiWick.Infinite (operator_inner analyze_basis mode_ae resolution_sq)


def ordered (F G : Symbol2 κ) (z : κ → ℂ) : ℂ :=
  ∑ i, conj ((F.grad i).val z) * (G.grad i).val z

theorem ordered_bound (F G : Symbol2 κ) (z : κ → ℂ) :
    ‖ordered F G z‖ ≤ ∑ i, (F.grad i).cap * (G.grad i).cap := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul ((F.grad i).bounded z) ((G.grad i).bounded z) (norm_nonneg _)
    ((norm_nonneg _).trans ((F.grad i).bounded z))

theorem ordered_swap (F G : Symbol2 κ) (z : κ → ℂ) :
    ordered G F z = conj (ordered F G z) := by
  simp only [ordered,map_sum,map_mul,starRingEnd_self_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- P quantizes {G,F} in this order. Each real probe is supplied as a
function of the raw z = (Q+iP)/√(2ℏ) coordinates. -/
def poisson (h : ℝ) (F G : Symbol2 κ) : Probe κ where
  value z := (2/h) * (ordered F G z).im
  measurable := by
    have hm : Measurable (ordered F G) :=
      Finset.measurable_sum _ fun i _ =>
        (continuous_star.measurable.comp (F.grad i).measurable).mul (G.grad i).measurable
    exact measurable_const.mul (Complex.continuous_im.measurable.comp hm)
  cap := |2/h| * ∑ i, (F.grad i).cap * (G.grad i).cap
  bounded z := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (ordered_bound F G z))
      (abs_nonneg _)

theorem ordered_difference {h : ℝ} (hh : 0 < h) (F G : Symbol2 κ) (z : κ → ℂ) :
    ordered F G z - ordered G F z = Complex.I * h * (poisson h F G).value z := by
  rw [ordered_swap F G z,poisson]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.im_eq_sub_conj]
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp

theorem ordered_form (F G : Symbol2 κ) (x y : Fock κ) :
    Integrable (fun z => conj (analyze κ x z) * ordered F G z * analyze κ y z) (law κ) ∧
    ⟪x,firstOp F G y⟫_ℂ = ∫ z, conj (analyze κ x z) * ordered F G z * analyze κ y z ∂law κ := by
  have hi := fun (i : κ) (_ : i ∈ Finset.univ) =>
    (F.grad i).integrable (G.grad i) x y
  simp only [ordered,Finset.mul_sum,Finset.sum_mul,firstOp_form,Envelope.cross]
  exact ⟨integrable_finset_sum _ hi,(integral_finset_sum _ hi).symm⟩

theorem poisson_asymmetry {h : ℝ} (hh : 0 < h) (F G : Symbol2 κ) :
    firstOp F G - firstOp G F = (Complex.I * (h:ℂ)) • (poisson h F G).op := by
  apply ContinuousLinearMap.ext
  intro y
  refine ext_inner_left ℂ fun x => ?_
  obtain ⟨ha,he⟩ := ordered_form F G x y
  obtain ⟨hb,hf⟩ := ordered_form G F x y
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,he,hf,← integral_sub ha hb,
    ContinuousLinearMap.smul_apply,inner_smul_right,Probe.op,operator_inner,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← sub_mul,← mul_sub,ordered_difference hh]
  ring

#print axioms poisson_asymmetry
end ADM.Quantum.Osgood
