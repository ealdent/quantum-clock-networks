import YamabeScale

/-! On the straight path u_t = 1 + t (u-1), the densitized derivative
u_t² ∇(2(u-1)/u_t) is exactly 2 ∇u. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open ShapeTime
open Half (Positive)
open Filter
open scoped Topology


def factor (u : R) (t : ℝ) : R := 2 * (u-1) * inv (ShapeTime.segment u t)

def path (z : Q) (u : R) (t : ℝ) :=
  region.move z (scale z (ShapeTime.segment u t ^ 4 - 1)) 1

variable {u : R} {t : ℝ}

theorem factor_mul (hp : Positive (ShapeTime.segment u t)) :
    ShapeTime.segment u t * factor u t = 2 * (u-1) := by
  rw [factor,mul_left_comm, times_inv hp,mul_one]

theorem grad_factor (hp : Positive (ShapeTime.segment u t)) :
    (ShapeTime.segment u t ^ 2) • grad chart (factor u t) = (2:R) • grad chart u := by
  funext i
  change ShapeTime.segment u t ^ 2 * chart.d i (factor u t) = 2 * chart.d i u
  have h := congrArg (chart.d i) (factor_mul hp)
  simp only [Derivation.leibniz,map_sub,Derivation.map_one_eq_zero,Conformal.d_two,sub_zero,
    smul_eq_mul,mul_zero,add_zero] at h
  have hs : chart.d i (ShapeTime.segment u t) = t • chart.d i u := by
    rw [ShapeTime.segment,map_add,Derivation.map_one_eq_zero,zero_add]
    rw [show chart.d i (t • (u-1)) = t • chart.d i (u-1) from
      (chart.d i).toLinearMap.map_smul t _, map_sub,Derivation.map_one_eq_zero,sub_zero]
  rw [hs] at h
  have e : (ShapeTime.segment u t * factor u t) * (t • chart.d i u) =
      2 * (ShapeTime.segment u t - 1) * chart.d i u := by
    rw [factor_mul hp,ShapeTime.segment,add_sub_cancel_left,mul_smul_comm,mul_smul_comm,
      smul_mul_assoc,mul_assoc]
  rw [sq,mul_assoc,eq_sub_iff_add_eq.mpr h,mul_sub,← mul_assoc _ (factor u t),e]
  ring

theorem path_eq (z : Q) (hp : Positive (ShapeTime.segment u t)) :
    path z u t = conformal z (pos_pow hp 4) := move_end z (pos_pow hp 4)

theorem path_q (z : Q) (hp : Positive (ShapeTime.segment u t)) :
    (g (path z u t)).q = (ShapeTime.segment u t ^ 4) • (g z).q := by
  rw [path_eq z hp,conformal_q]

theorem path_flux (z : Q) (hp : Positive (ShapeTime.segment u t)) :
    flux (path z u t) (factor u t) = (2:R) • flux z u := by
  rw [flux,flux,scale_dens hp (path_q z hp),scale_apply,← apply_mul,grad_factor hp,apply_mul]

theorem path_lap (z : Q) (hp : Positive (ShapeTime.segment u t)) :
    lap (path z u t) (factor u t) = 2 * lap z u := by
  rw [lap,lap,path_flux z hp]
  simp only [Electric.Chart.div,Pi.smul_apply,smul_eq_mul,Derivation.leibniz,
    Conformal.d_two,mul_zero,add_zero,Finset.mul_sum]

theorem path_zero (z : Q) (u : R) : path z u 0 = z := by
  have e : Positive (ShapeTime.segment u 0) := by rw [ShapeTime.segment,zero_smul,add_zero]; exact pos_one
  rw [path_eq z e]
  apply Subtype.ext
  change pack (ShapeTime.segment u 0 ^ 4 • (g z).q,phi z) = z.val
  rw [ShapeTime.segment,zero_smul,add_zero,one_pow,one_smul]
  exact pack_unpack _

theorem path_one (z : Q) (hu : Positive u) :
    path z u 1 = conformal z (pos_pow hu 4) := by
  rw [path,ShapeTime.segment,one_smul,add_sub_cancel,move_end z (pos_pow hu 4)]

#print axioms grad_factor
#print axioms path_lap
end ADM.Quantum.Yamabe
