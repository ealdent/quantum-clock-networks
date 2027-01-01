import LatticeChartSmooth

/-! # Real power series for individual joint harmonics -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff

/-- All Taylor orders of sine and cosine are handled by the imaginary
part of a unit complex phase. -/
def coefficient (b : ℝ) (n : ℕ) :=
  (Complex.exp (b * Complex.I) * Complex.I^n).im / (n.factorial : ℝ)

theorem coefficient_bound (b : ℝ) (n : ℕ) :
    |coefficient b n| ≤ 1 / (n.factorial : ℝ) := by
  rw [coefficient,abs_div,abs_of_pos (by positivity : 0 < (n.factorial : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,norm_pow,Complex.norm_I,one_pow,one_mul]

theorem coefficient_series (b t : ℝ) :
    HasSum (fun n : ℕ => coefficient b n * t^n) (Real.sin (b+t)) := by
  have he := NormedSpace.expSeries_div_hasSum_exp ℂ (t*Complex.I)
  rw [← Complex.exp_eq_exp_ℂ] at he
  have ha := Complex.imCLM.hasSum (he.mul_left (Complex.exp (b*Complex.I)))
  rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add] at ha
  have hp (n : ℕ) :
      Complex.exp (b*Complex.I) * ((t*Complex.I)^n / n.factorial) =
        (Complex.exp (b*Complex.I) * Complex.I^n) * ((t^n / (n.factorial:ℝ) : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow]
    ring
  have hi (z : ℂ) (x : ℝ) : (z*(x:ℂ)).im = z.im*x := by simp [Complex.mul_im]
  simp only [hp,Complex.imCLM_apply,Complex.exp_ofReal_mul_I_im,
    hi] at ha
  convert ha using 1
  funext n
  unfold coefficient
  ring

def Term.power (a : Term E) (y : Term.Joint E) :
    FormalMultilinearSeries ℝ (Term.Joint E) ℝ := fun n =>
  (a.c * coefficient (a.wavevector y + a.r) n) •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
      (fun _ => a.wavevector)

theorem Term.power_bound (a : Term E) (y : Term.Joint E) (n : ℕ) :
    ‖a.power y n‖ ≤ a.mass := by
  rw [power,norm_smul,Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (coefficient_bound _ _) (abs_nonneg _))
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _)
    (by positivity)).trans ?_
  simp only [ContinuousMultilinearMap.norm_mkPiAlgebra,one_mul,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  rw [show |a.c| * (1 / (n.factorial:ℝ)) * ‖a.wavevector‖^n =
    |a.c| * (‖a.wavevector‖^n / n.factorial) by ring]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (Real.pow_div_factorial_le_exp _ (norm_nonneg _) n).trans
    (Real.exp_le_exp.mpr a.wavevector_bound)

theorem Term.series (a : Term E) (y h : Term.Joint E) :
    HasSum (fun n : ℕ => a.power y n (fun _ => h)) (a.sample (y+h)) := by
  have he := (coefficient_series (a.wavevector y + a.r) (a.wavevector h)).mul_left a.c
  rw [sample_eq,Function.comp_apply,profile,map_add,add_right_comm]
  simpa only [power,ContinuousMultilinearMap.smul_apply,smul_eq_mul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_assoc] using he

#print axioms Term.power_bound
#print axioms Term.series
end ADM.Quantum.LatticeChart
