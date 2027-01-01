import DensityCovADM
import HalfLapseDyadic
import HJProducts
import WeightOrderSquares

/-! # A two-shift identity for densities with opposite weights -/
noncomputable section
namespace ADM.Quantum.Reciprocal
open TorusSpace Wheeler HJ Half Weight
open Positivity (axisShift axis_dir)
set_option synthInstance.maxHeartbeats 245000
set_option maxHeartbeats 1100000

variable {A B : L} {r : ℝ}

def smear (A : L) (f : R) : L := region.constant f * A

def hit (A : L) (h f : R) : Wave :=
  D (axisShift 0 h) (atom (smear A f))

theorem hit_at (hA : DensityFactor A r) (h f : R) (z : Q) :
    (hit A h f).val z =
      -Complex.I * (avg (f * (h * chart.d 0 (region.read z A) -
        (r • chart.d 0 h) * region.read z A)) : ℝ) := by
  have e := hA.move (axisShift 0 h) z
  rw [axis_dir,DensityCov.axis_div,map_mul,Region.read_const] at e
  rw [hit,D_atom,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,atom_apply,
    (tangent _).value]
  congr 2
  change pairing (region.mom z _) ((tangent _).X z) = _
  rw [← region.euler,smear,Region.velocity_mul,Region.velocity_const,zero_mul,zero_add,
    Region.read_const,e,add_sub_cancel_left]

theorem two_rates (r : ℝ) (x : R) :
    sn 0 * (cs 0 * chart.d 0 x - (r • chart.d 0 (cs 0)) * x) -
    cs 0 * (sn 0 * chart.d 0 x - (r • chart.d 0 (sn 0)) * x) = r • x := by
  apply eval_ext
  intro y
  have e := congrArg (eval y) (circle 0)
  rw [map_add,map_pow,map_pow,map_one] at e
  simp only [d_sn,d_cs,ite_true,map_mul,map_sub,map_neg,map_smul,smul_eq_mul]
  linear_combination r * eval y x * e

theorem two_shifts (hA : DensityFactor A r) :
    hit A (cs 0) (sn 0) - hit A (sn 0) (cs 0) =
      (-Complex.I * (r:ℂ)) • atom A := by
  apply Subtype.ext
  funext z
  rw [Submodule.coe_sub,Pi.sub_apply,hit_at hA,hit_at hA,← mul_sub,← Complex.ofReal_sub,
    ← map_sub,two_rates,map_smul,smul_eq_mul,Complex.ofReal_mul,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,atom_apply,mul_assoc]
  rfl

#print axioms hit_at
#print axioms two_rates
#print axioms two_shifts
end ADM.Quantum.Reciprocal
