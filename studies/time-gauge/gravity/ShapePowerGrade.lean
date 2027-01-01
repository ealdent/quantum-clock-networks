import ShapePowerBase
import AntisymScale

/-! # The exact joint grades of all integer powers, on the entire configuration space -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem ratio_metric {y z : Q} (h : (g y).q = (g z).q) :
    region.read y invariantRatio = region.read z invariantRatio := by
  rw [invariantRatio,map_mul,map_mul,map_pow,map_pow,read_w,read_w,
    ShapeTime.fourth_metric h,ShapeTime.g_ext h]

theorem ratio_path (z : Q) (t : ℝ) :
    region.read (path z t) invariantRatio = Real.exp (-4*t) • region.read z invariantRatio := by
  have h : Half.Positive (constR R (Real.exp (4/3*t))) :=
    fun _ => Real.exp_pos _
  have e : (g (path z t)).q = constR R (Real.exp (4/3*t)) • (g z).q := by
    rw [path_q]
    funext i j
    exact Algebra.smul_def (Real.exp (4/3*t)) ((g z).q i j)
  rw [invariantRatio,map_mul,map_mul,map_pow,map_pow,read_w,read_w,
    ShapeTime.shape_fourth h e,Antisym.w_path,pow_two,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,mul_smul_comm,smul_smul,← Real.exp_add,
    show -2*t + -2*t = -4*t by ring,pow_two]

theorem ratio_pow_path (z : Q) (t : ℝ) (j : ℕ) :
    region.read (path z t) invariantRatio ^ j =
      Real.exp (-4*(j:ℝ)*t) • region.read z invariantRatio ^ j := by
  rw [ratio_path]
  apply eval_ext
  intro x
  simp only [map_pow,map_smul,smul_eq_mul,mul_pow,← Real.exp_nat_mul]
  rw [show (j:ℝ)*(-4*t) = -4*j*t by ring]

theorem insertion_joint (N : R) (j : ℕ) :
    Joint (12*(j:ℤ)-3) 1 (insertion N j) := by
  constructor
  · intro t
    apply Subtype.ext
    funext z
    have hv : (g (path z t)).v = Real.exp (2*t) • (g z).v := by
      rw [← sigma_sq,← sigma_sq,path_sigma,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul,
        ← Real.exp_add,← two_mul,pow_two]
    rw [pre_at,insertion_at,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      insertion_at,hv,path_phi,ratio_pow_path]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,← Real.exp_add,map_smul,smul_eq_mul,
      character,ex,Complex.ofReal_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    congr 3
    ring
  · intro s
    apply Subtype.ext
    funext z
    rw [rho_eval,insertion_at,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      insertion_at,rescalar_phi,rescalar_metric,ratio_metric (y:=rescalar s z) (z:=z) rfl]
    simp only [smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,character,ex,
      Complex.ofReal_mul,Int.cast_one,one_mul]

#print axioms ratio_metric
#print axioms ratio_path
#print axioms ratio_pow_path
#print axioms insertion_joint

end ADM.Quantum.Response.Order
