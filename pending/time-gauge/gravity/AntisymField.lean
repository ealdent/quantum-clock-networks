import ResponseLaw
import TwoTransport
import RetardedRecover

/-! # Lie transport of the scalar half-density by a field-dependent shift -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

def xi (r s : R) : Vec L :=
  fun i => metric.w * metric.metricShift (c r) (c s) i

def actual (z : Q) (r s : R) : Vec R := (g z).w • (g z).metricShift r s

def lie (Y : Vec L) (f : R) : L :=
  region.space.dir Y (c f) + half L * region.space.div Y * c f

theorem read_xi (z : Q) (r s : R) (i : I) :
    region.read z (xi r s i) = actual z r s i := by
  rw [xi,map_mul,read_w,c,c,read_metricShift]
  rfl

theorem read_lie (z : Q) (r s f : R) :
    region.read z (lie (xi r s) f) = HalfFock.transport (actual z r s) f := by
  simp only [lie,Electric.Chart.dir,Electric.Chart.div,map_mul,map_add,map_sum,
    Region.read_space,read_c,read_xi,HalfFock.transport,half,AlgHom.commutes,
    Algebra.smul_def]
  ring

theorem shift_x (z : Q) (r s : R) :
    (Half.shiftBy metric.w r s).X z = (tangent (actual z r s)).X z := by
  have e := Half.shift_square Half.factor r s z
  rw [Half.factor_sq,← map_pow,Half.factor_sq,read_w] at e
  rw [e,tangent_X]
  rfl

theorem ordinary (X : Vec R) (f : R) (z : Q) :
    region.calculus.value z ((tangent X).S (probe f)) =
      -region.calculus.value z (probe (HalfFock.transport X f)) := by
  have e := Two.generator_shift Interaction.variableField X f
  change D X (atom (probe f)) = Complex.I • atom (probe (HalfFock.transport X f)) at e
  rw [D_atom] at e
  have h := congrArg (fun v : Wave => v.val z) e
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,atom_apply,
    neg_mul,← mul_neg] at h
  have p := mul_left_cancel₀ Complex.I_ne_zero h
  exact neg_eq_iff_eq_neg.mp (Complex.ofReal_injective (by rw [Complex.ofReal_neg]; exact p))

theorem shift_probe (r s f : R) :
    mult ((Half.shiftBy metric.w r s).S (probe f)) = -position (lie (xi r s) f) := by
  have e (z : Q) : region.calculus.value z ((Half.shiftBy metric.w r s).S (probe f)) =
      -region.calculus.value z (field (lie (xi r s) f)) := by
    rw [(Half.shiftBy metric.w r s).value,shift_x,← (tangent (actual z r s)).value,ordinary]
    apply congrArg Neg.neg
    apply congrArg avg
    simp only [field,probe,Weight.smearedHalf,map_mul,Region.read_const,read_lie]
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  simp only [position,LinearMap.neg_apply,Submodule.coe_neg,Pi.neg_apply,
    mult_apply,e,Complex.ofReal_neg,neg_mul]

#print axioms read_lie
#print axioms shift_probe
end ADM.Quantum.Response.Antisym
