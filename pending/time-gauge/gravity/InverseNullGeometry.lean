import HalfPure
import KernelTraceMean
import WeightOrderGeometry
import WeightOrderQuotient

/-!
# Weighted squares and ordinary squares on actual configurations

The order inequalities use only the listed integrated labels. In
particular they require no assumption that the volume itself appears
as a label on the test domain.
-/
noncomputable section
namespace ADM.Quantum.InverseNull
open TorusSpace Wheeler HJ Weight Weight.OrderTest
open Half (Low Pure)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1100000

theorem inverse_low : Low metric.w := ⟨-3/2,by norm_num,inverse_eigen⟩

theorem weighted (z : Q) (a : L) (t : ℝ) :
    0 ≤ region.calculus.value z ((a*a)*metric.v) + t * region.calculus.value z a +
      (t^2/4) * region.calculus.value z metric.w := by
  let b := region.read z a
  have hp : 0 ≤ avg ((b*b)*(g z).v + t • b + (t^2/4) • (g z).w) := by
    apply KernelTrace.mean_nonneg
    intro x
    have hw := congrArg (eval x) (g z).volume
    rw [map_mul,map_one] at hw
    simp only [map_add,map_mul,map_smul,smul_eq_mul]
    apply nonneg_of_mul_nonneg_left _ (g_positive z x)
    calc
      _ = (eval x (g z).v * eval x b + t/2)^2 := by linear_combination (t^2/4) * hw
      _ ≥ 0 := sq_nonneg _
  change 0 ≤ avg (region.read z ((a*a)*metric.v)) + t * avg b +
    (t^2/4) * avg (region.read z metric.w)
  rw [map_mul (region.read z),map_mul (region.read z),read_v,read_w]
  simpa only [map_add,map_smul,smul_eq_mul,b] using hp

theorem mean_square (z : Q) (a : L) :
    (region.calculus.value z a)^2 ≤ region.calculus.value z (a*a) := by
  change (avg (region.read z a))^2 ≤ avg (region.read z (a*a))
  rw [map_mul]
  simpa only [mul_one,one_pow,avg_one,pow_two] using KernelTrace.cauchy (region.read z a) 1

variable {G : L → Prop} {a : L}

theorem weighted_test (ha : G a) (hb : G ((a*a)*metric.v)) (hw : G metric.w) (t : ℝ) :
    Pointwise (label hb + (t:ℂ) • label ha + ((t^2/4:ℝ):ℂ) • label hw) := by
  intro z
  refine ⟨_,weighted z a t,?_⟩
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,label_val,Complex.ofReal_add,Complex.ofReal_mul]

theorem mean_square_test (ha : G a) (hb : G (a*a)) :
    Pointwise (label hb - square (label ha)) := by
  intro z
  refine ⟨_,sub_nonneg.mpr (mean_square z a),?_⟩
  change (label hb).val.val z - (square (label ha)).val.val z = _
  rw [square,adj_label,times_val,label_val,label_val,Complex.ofReal_sub,pow_two,
    Complex.ofReal_mul]

#print axioms weighted_test
#print axioms mean_square_test
end ADM.Quantum.InverseNull
