import NormalWaveFields
import ADMLinearLapse

/-! # The derived field momentum is exactly the shift, without an additive term -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

theorem vertical_bracket (f : R) :
    move (Calculus.D xL) (Calculus.D (xQ f)) = (3/8:ℂ) • Calculus.D (slide f) := by
  let t := slide ((3/8:ℝ) • f)
  have e (z : Q) : t.X z = (3/8:ℝ) • (slide f).X z := by
    rw [show t = slide ((3/8:ℝ) • f) from rfl,slide_X,slide_X]
    funext j
    cases j with
    | none => rfl
    | some p => exact (smul_zero (3/8:ℝ) : (3/8:ℝ) • (0:R) = 0).symm
  have b (z : Q) : (xQ f).dX z (xL.X z) - xL.dX z ((xQ f).X z) = t.X z := by
    have w (z : Q) : (xQ f).X z = pack (0,half R * (g z).w * f) := by
      rw [xQ_X,step,kernel_A,scalar_mom,unpack_pack,Symbol.A_eq]
      simp only [Symbol.K,both_act,zero_act,act_zero,ADM.pair_zero,mul_zero,zero_smul,
        sub_zero,smul_zero,one_mul]
    rw [xQ_dX,w,xL_dX,sub_zero,e]
  rw [move_swap,move,Calculus.DD _ _ t b,smul_smul,Complex.I_mul_I,shift_scale _ _ _ e]
  push_cast
  module

theorem wave_momentum (u : Interaction) (r : ℝ) (f : R) :
    momentum (H u r 1) mult f = Calculus.D (slide f) := by
  change move ((2/3:ℂ) • move (move (H u r 1) (mult squareDensity)) (H u r 1))
    (mult (fieldTest f)) = _
  rw [smul_move,through ((wave_kinematics u r).neutral .sq f),
    flux_derivative _ xL xL_X,flux_derivative _ (xQ f) (xQ_X f),smul_move,
    move_smul,vertical_bracket]
  module

theorem vertical_kernel (z : Q) (p : Fields J) (f : R) :
    (kernel 1).dA z ((slide f).X z) p = 0 := by
  rw [kernel_dA,slide_X,project_pack _ (fun _ _ => rfl),unpack_pack]
  simp only [Symbol.dA,Symbol.dK,Metric.dw,both_act,zero_act,act_zero,ADM.pair_zero,
    zero_pair,mul_zero,neg_zero,zero_smul,lowered_zero,smul_zero,sub_zero,add_zero,zero_mul]
  funext j
  cases j <;> rfl

theorem vertical_kinetic (f : R) :
    move (Calculus.D (slide f)) (gravK 1) = 0 := by
  let u := Interaction.const 0
  let h := normal u 0 0
  let n := region.normal (kernel 1) 0
  have e := Calculus.DH region.locality (slide f) n h
  have hz (z : Q) (p : Fields J) : h.A z p = 0 := by
    change (kernel 0).A z p = 0
    rw [scale_kernel 0]
    funext j
    exact zero_mul _
  have q : ∀ z, region.calculus.pair (region.calculus.momentum z n.U) ((slide f).X z) =
      -region.calculus.value z h.U := by
    intro z
    change pairing (region.mom z 0) _ = -region.calculus.value z (potentialDensity u 0 0)
    rw [← region.euler]
    have ho : region.velocity z 0 ((slide f).X z) = 0 := by
      simpa only [map_zero] using region.velocity_const z ((slide f).X z) 0
    simp only [ho,potentialDensity,map_zero,zero_mul,value_zero,neg_zero]
  have g : Calculus.D (slide f) * gravK 1 - gravK 1 * Calculus.D (slide f) =
      Complex.I • H u 0 0 := by
    refine e ?_ q
    intro z a b
    simp only [slide_dX,hz,map_zero]
    change pairing _ ((kernel 1).dA z ((slide f).X z) _) - (0:ℝ) - 0 = -0
    rw [vertical_kernel,map_zero,sub_zero,sub_zero,neg_zero]
  rw [move,g,H_zero,smul_zero,smul_zero]
#print axioms vertical_bracket
#print axioms wave_momentum
#print axioms vertical_kernel
#print axioms vertical_kinetic
end ADM.Quantum.NormalField
