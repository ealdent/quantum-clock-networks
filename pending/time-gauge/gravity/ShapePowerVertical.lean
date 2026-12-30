import ShapePowerGrade
import ShapePowerTrace

/-! # Exact action of the scalar Euler term, for arbitrary prescribed lapse -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem ratio_basic : Basic invariantRatio := by
  intro z f
  apply eval_ext
  intro x
  rw [map_zero]
  apply ((region.jet z invariantRatio (vert f)).base.pointwise x).unique
  apply (hasDerivAt_const (0:ℝ) (eval x (region.read z invariantRatio))).congr_of_eventuallyEq
  filter_upwards [move_line z (0,f) (fun _ _ => rfl)] with t h
  apply congrArg (eval x)
  apply ratio_metric
  funext i j
  change (region.move z (pack (0,f)) t).val (some (i,j)) = z.val (some (i,j))
  rw [h,Pi.add_apply,Pi.smul_apply]
  change _ + t • (0:R) = _
  rw [smul_zero,add_zero]

theorem ratio_pow_basic (j : ℕ) : Basic (invariantRatio ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero]
    simpa only [map_one] using basic_const 1
  | succ j h =>
    rw [pow_succ]
    exact h.mul ratio_basic

theorem insertion_scalar (N : R) (j : ℕ) (z : Q) :
    (scalarDrift (N*sigma z) (insertion 1 j)).val z =
      -2 * (insertion N j).val z := by
  let a := metric.v * scalar * invariantRatio ^ j
  have t : v₀ z ((dilation (N*sigma z)).S a) =
      2 * v₀ z (region.constant N * a) := by
    rw [dilation,vertical_rate]
    change avg _ = 2 * avg (region.read z _)
    rw [two_mul (avg _),← map_add]
    congr 1
    unfold a
    rw [Region.velocity_mul,Region.velocity_mul,ratio_pow_basic j z,
      show ∀ f, region.velocity z metric.v (vert f) = 0 from NormalField.vertical_v z,
      vert_phi,read_v]
    simp only [map_mul,map_ofNat,read_frozen,read_scalar,Region.read_const,read_v]
    ring
  have e := LinearMap.congr_fun (scalar_differentiates (N*sigma z) a) seed
  rw [br_apply,mult_seed,scalar_seed,map_zero,sub_zero,LinearMap.smul_apply,mult_seed] at e
  rw [insertion,map_one,one_mul,e,w_smul,atom_apply,t,insertion,atom_apply]
  unfold a
  push_cast
  ring

#print axioms ratio_basic
#print axioms insertion_scalar

end ADM.Quantum.Response.Order
