import AlgebraicLocal
import HJProducts

/-! # The fixed spatial generators have their own local inverse

The observable uses the trace of the spatial connection in the periodic
coordinate frame. Only v⁻¹ ∂v is used, so no logarithm is added to the
algebra of test fields. -/
noncomputable section
namespace ADM.Quantum.Algebraic
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1060000
set_option synthInstance.maxHeartbeats 190000

abbrev axisX (t : R) := Positivity.axisShift 0 t

theorem within_axis {B t : R} (ht : ∀ s : R, s * B = 0 → s * t = 0) :
    Within B (tangent (axisX t)) := by
  intro s hs z
  have e (k : I) : s * axisX t k = 0 := by
    simp only [axisX,Positivity.axisShift]
    split
    · exact ht s hs
    · exact mul_zero _
  have ed (l k : I) : s * chart.d l (axisX t k) = 0 :=
    preserves_zero (Contact.Local.d s l) (e k)
  funext i
  rw [Contact.fieldMult_apply,tangent_X,Pi.zero_apply]
  rcases i with _ | ⟨i,j⟩
  · change s * chart.dir (axisX t) (phi z) = 0
    rw [Positivity.axis_dir,← mul_assoc,ht s hs,zero_mul]
  · change s * lie chart (axisX t) (g z).q i j = 0
    rw [lie,Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [mul_add,mul_add,← mul_assoc,e,zero_mul,mul_left_comm s ((g z).q k j),ed,mul_zero,
      mul_left_comm s ((g z).q i k),ed,mul_zero,add_zero,add_zero]

def traceLabel : L := metric.w * region.space.d 0 metric.v

def logGrad (z : Q) : R := (g z).w * chart.d 0 (g z).v

theorem axis_div (t : R) : chart.div (axisX t) = chart.d 0 t := by
  rw [Electric.Chart.div,Finset.sum_eq_single 0]
  · simp [axisX,Positivity.axisShift]
  · intro i _ hi
    simp [axisX,Positivity.axisShift,hi]
  · simp

theorem logGrad_shift (t : R) (z : Q) :
    region.velocity z traceLabel ((tangent (axisX t)).X z) =
    chart.d 0 (t * logGrad z + chart.d 0 t) := by
  rw [traceLabel,tangent_X,Region.velocity_mul,Region.velocity_space,Region.read_space,
    read_v,read_w,velocity_v,velocity_w,project_pack _ (Symbol.v_sym _ _ _),unpack_pack]
  change (g z).dw ((g z).shiftT (axisX t)) * chart.d 0 (g z).v +
    (g z).w * chart.d 0 ((g z).dv ((g z).shiftT (axisX t))) = _
  rw [Metric.invvol_rate,Metric.vol_rate,densityRate,axis_div,
    Positivity.axis_dir,Positivity.axis_dir]
  simp only [logGrad,map_add,Derivation.leibniz,smul_eq_mul]
  have e := (g z).volume
  calc
    _ = t * ((g z).w * chart.d 0 (chart.d 0 (g z).v) +
            chart.d 0 (g z).v * chart.d 0 (g z).w) +
        (g z).w * chart.d 0 (g z).v * chart.d 0 t +
        chart.d 0 (chart.d 0 t) * ((g z).v * (g z).w) := by ring
    _ = _ := by rw [e]; ring

def connectionTest (f : R) : L := region.constant f * traceLabel

theorem probe_rate (t f : R) (z : Q) :
    avg (region.velocity z (connectionTest f) ((tangent (axisX t)).X z)) =
      -avg (chart.d 0 f * (t * logGrad z + chart.d 0 t)) := by
  rw [connectionTest,Region.velocity_mul,Region.velocity_const,Region.read_const,
    zero_mul,zero_add,logGrad_shift]
  have h := stokes 0 (f * (t * logGrad z + chart.d 0 t))
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,mul_comm _ (chart.d 0 f)] at h
  exact eq_neg_of_add_eq_zero_left h

#print axioms within_axis
#print axioms axis_div
#print axioms logGrad_shift
#print axioms probe_rate
end ADM.Quantum.Algebraic
