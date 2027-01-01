import HalfDefect

/-! # Product identities for the metric shift on a half-density -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
open Electric.Chart
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1200000

variable (z : Q) (N M f h : R)

theorem drag_one :
    drag z 1 f = (g z).w • applyVec (g z).b (grad chart f) := by
  have e : grad chart 1 = 0 := funext fun i => Derivation.map_one_eq_zero (chart.d i)
  rw [drag,Metric.metricShift,Metric.wedge,e,smul_zero,sub_zero,one_smul]

theorem drag_wedge :
    drag z N M = N • drag z 1 M - M • drag z 1 N := by
  rw [drag_one,drag_one,drag,Metric.metricShift,Metric.wedge,apply_sub,
    apply_mul,apply_mul,smul_sub,smul_comm _ N,smul_comm _ M]

theorem drag_product :
    drag z 1 (N*M) = N • drag z 1 M + M • drag z 1 N := by
  rw [drag_one,drag_one,drag_one,grad_mul,apply_add,apply_mul,apply_mul,
    smul_add,smul_comm _ N,smul_comm _ M]

theorem drag_symm :
    chart.dir (drag z 1 N) M = chart.dir (drag z 1 M) N := by
  rw [drag_one,drag_one,scale_dir,scale_dir]
  congr 1
  change dot _ (grad chart M) = dot _ (grad chart N)
  rw [dot_comm,dot_sym (g z).sb,dot_comm]

theorem div_subtract (X Y : Vec R) :
    chart.div (X-Y) = chart.div X - chart.div Y := by
  simp only [Electric.Chart.div,Pi.sub_apply,map_sub,Finset.sum_sub_distrib]

theorem drag_difference :
    HalfFock.transport (drag z N M) f =
      HalfFock.transport (drag z 1 M) (N*f) - HalfFock.transport (drag z 1 N) (M*f) := by
  rw [drag_wedge]
  apply eval_ext
  intro x
  simp only [HalfFock.transport,div_subtract,Electric.Chart.div_mul,sub_dir,scale_dir,dir_mul,
    drag_symm z M N,map_sub,map_add,map_mul,map_smul,smul_eq_mul]
  ring

theorem drag_cross :
    HalfFock.transport (drag z 1 (N*M)) f =
      HalfFock.transport (drag z 1 N) (M*f) + HalfFock.transport (drag z 1 M) (N*f) -
        f * chart.dir (drag z 1 N) M := by
  rw [drag_product]
  apply eval_ext
  intro x
  simp only [HalfFock.transport,div_add,Electric.Chart.div_mul,add_dir,scale_dir,dir_mul,
    drag_symm z M N,map_sub,map_add,map_mul,map_smul,smul_eq_mul]
  ring

#print axioms drag_one
#print axioms drag_wedge
#print axioms drag_product
#print axioms drag_symm
#print axioms drag_difference
#print axioms drag_cross
end ADM.Quantum.Half
