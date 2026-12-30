import HalfDrag

/-! # Recovering the inverse-metric tensor from normal words

No unsmeared field multiplier is assumed to act on the domain.
Both arguments below carry a smearing, independent of the lapse
products used to generate them.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 245000
set_option maxHeartbeats 1150000

variable (u : Interaction) (Λ : ℝ) (f k h : R)

def first (f h : R) := defect u Λ 1 f h
def second (f k h : R) := first u Λ (f*k) h - first u Λ f (k*h) - first u Λ k (f*h)

theorem defect_first : defect u Λ f k h = first u Λ k (f*h) - first u Λ f (k*h) := by
  apply Subtype.ext
  funext z
  rw [first,first,Submodule.coe_sub,Pi.sub_apply,defect_value,defect_value,defect_value,
    drag_difference,sub_mul,map_sub,Complex.ofReal_sub]
  ring

theorem second_value (z : Q) : (second u Λ f k h).val z =
    (avg (h * chart.dir (drag z 1 f) k * coefficient u Λ z) : ℂ) := by
  simp only [second,first,Submodule.coe_sub,Pi.sub_apply,defect_value,
      drag_cross,sub_mul,add_mul,map_sub,map_add,Complex.ofReal_sub,Complex.ofReal_add]
  ring

theorem second_symm : second u Λ f k h = second u Λ k f h := by
  apply Subtype.ext
  funext z
  rw [second_value,second_value,drag_symm]

theorem second_product (g : R) :
    second u Λ (f*g) k h = second u Λ g k (f*h) + second u Λ f k (g*h) := by
  apply Subtype.ext
  funext z
  rw [Submodule.coe_add,Pi.add_apply,second_value,second_value,second_value,drag_product,
    Electric.Chart.add_dir,Electric.Chart.scale_dir,Electric.Chart.scale_dir,
    ← Complex.ofReal_add,← map_add]
  exact congrArg (fun a => (avg a : ℂ)) (by ring)

#print axioms defect_first
#print axioms second_value
#print axioms second_symm
#print axioms second_product
end ADM.Quantum.Half
