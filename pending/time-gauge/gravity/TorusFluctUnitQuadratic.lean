import TorusFluctUnitRaise

/-! # Compressing the unbounded real quadratic after a matrix unit -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open AntiWick.Infinite (law analyze resolution)

private def q (w : ℂ) := ((2 * w.im^2 : ℝ) : ℂ)

private theorem q_expand (w : ℂ) :
    q w = w * conj w - conj w ^ 2 / 2 - w ^ 2 / 2 := by
  rw [q,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow,
    Complex.im_eq_sub_conj,div_pow,mul_pow,Complex.I_sq]
  ring

private theorem q_mem (i : AllMode) (p m : ℕ) (y : Space) :
    MemLp (fun z => q (z i) * analyze AllMode (E i p m y) z) 2 (law AllMode) := by
  have hq : Measurable (fun z : AllMode → ℂ => q (z i)) := by
    unfold q
    fun_prop
  apply (Lp.memLp (analyze AllMode (E i (p+2) m y))).of_le_mul (c:=2 * rise p 2)
    (hq.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
  filter_upwards [E_raise_norm i p m 2 y] with z hz
  have h : (z i).im^2 ≤ ‖z i‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (z i)) 2
  rw [Pi.mul_apply,norm_mul,q,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    mul_assoc,mul_assoc,← hz]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (by norm_num)

/-- Apply the quadratic only on the fixed-occupation image and project back.
There is no claim that multiplication by the quadratic is bounded on the whole space. -/
def shearImage (i : AllMode) (p m : ℕ) (y : Space) : Space :=
  (analyze AllMode).toContinuousLinearMap.adjoint ((q_mem i p m y).toLp _)

theorem shearImage_form (i : AllMode) (p m : ℕ) (x y : Space) :
    ⟪x,shearImage i p m y⟫_ℂ =
      ∫ z, conj (analyze AllMode x z) * ((2 * (z i).im^2:ℝ):ℂ) *
        analyze AllMode (E i p m y) z ∂law AllMode := by
  rw [shearImage,ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(q_mem i p m y).coeFn_toLp] with z he
  rw [he,RCLike.inner_apply',mul_assoc]
  rfl

theorem shearImage_integrable (i : AllMode) (p m : ℕ) (x y : Space) :
    Integrable (fun z => conj (analyze AllMode x z) * ((2 * (z i).im^2:ℝ):ℂ) *
      analyze AllMode (E i p m y) z) (law AllMode) := by
  refine (L2.integrable_inner (𝕜:=ℂ) (analyze AllMode x) ((q_mem i p m y).toLp _)).congr ?_
  filter_upwards [(q_mem i p m y).coeFn_toLp] with z he
  rw [he,RCLike.inner_apply',mul_assoc]
  rfl

private theorem pairing_int (x y : Space) :
    Integrable (fun z => conj (analyze AllMode x z) * analyze AllMode y z) (law AllMode) := by
  refine (L2.integrable_inner (𝕜:=ℂ) (analyze AllMode x) (analyze AllMode y)).congr ?_
  exact ae_of_all _ fun _ => RCLike.inner_apply' _ _

private theorem q_pair (w u v : ℂ) :
    conj u * q w * v =
    conj (conj w * u) * (conj w * v) -
      conj u * (conj w ^ 2 * v) / 2 - conj (conj w ^ 2 * u) * v / 2 := by
  rw [q_expand,map_mul,map_mul,map_pow,starRingEnd_self_apply]
  ring

/-- In the occupation basis the quadratic pairs through three ordinary Fock
inner products. The two powers on the test vector account for the lowering term. -/
theorem shearImage_seat (i : AllMode) (p m k : ℕ) (r : Rest i) (y : Space) :
    ⟪basis AllMode (seat i k r),shearImage i p m y⟫_ℂ =
    ((slotStep k:ℂ) * slotStep p) *
      ⟪basis AllMode (seat i (k+1) r),E i (p+1) m y⟫_ℂ -
    (rise p 2:ℂ) / 2 * ⟪basis AllMode (seat i k r),E i (p+2) m y⟫_ℂ -
    (rise k 2:ℂ) / 2 * ⟪basis AllMode (seat i (k+2) r),E i p m y⟫_ℂ := by
  have hk : ∀ᵐ z ∂law AllMode,
      conj (z i)^2 * analyze AllMode (basis AllMode (seat i k r)) z =
      (rise k 2:ℂ) * analyze AllMode (basis AllMode (seat i (k+2) r)) z := by
    simpa only [E_basis,if_true] using E_raise_pow i k k 2 (basis AllMode (seat i k r))
  have h1 := (pairing_int (basis AllMode (seat i (k+1) r)) (E i (p+1) m y)).const_mul
    ((slotStep k:ℂ) * slotStep p)
  have h2 := (pairing_int (basis AllMode (seat i k r)) (E i (p+2) m y)).const_mul
    ((rise p 2:ℂ) / 2)
  have h3 := (pairing_int (basis AllMode (seat i (k+2) r)) (E i p m y)).const_mul
    ((rise k 2:ℂ) / 2)
  rw [shearImage_form,← resolution,← resolution,← resolution,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub h1 h2,← integral_sub (h1.sub' h2) h3]
  apply integral_congr_ae
  filter_upwards [seat_raise i k r,E_raise i p m y,E_raise_pow i p m 2 y,hk]
    with z hu hv hv' hu'
  rw [← show q (z i) = ((2 * (z i).im^2:ℝ):ℂ) from rfl,q_pair,hu,hv,hv',hu',
    map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  ring

#print axioms shearImage_form
#print axioms shearImage_integrable
#print axioms shearImage_seat

end ADM.Quantum.Osgood.Fluct
