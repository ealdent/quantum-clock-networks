import ScalarWardScheme

/-! # Skew spatial generators with an exact invariant seed -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000

def vec (X : Drift) : Module.End ℝ Body where
  toFun x := (zeroLie X x.1,oneLie X x.2.1,twoLie X x.2.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def covec (X : Drift) : Module.End ℝ Body where
  toFun x := (topLie X x.1,twoLie X x.2.1,oneLie X x.2.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem body_skew (X : Drift) (x y : Body) :
    form (vec X x) y + form x (covec X y) = 0 := by
  have hm := top_pair X y.2.2 x.2.2
  rw [dot_swap (cov X y.2.2),dot_swap y.2.2] at hm
  change avg (act X x.1*y.1) + avg (dot (cov X x.2.1) y.2.1) +
    avg (dot (chart.drag X x.2.2) y.2.2) +
    (avg (x.1 * (act X y.1 + chart.div X*y.1)) +
    avg (dot x.2.1 (chart.drag X y.2.1)) + avg (dot x.2.2 (cov X y.2.2))) = 0
  linarith only [hm,top_pair X x.2.1 y.2.1,scalar_pair X x.1 y.1]

def D (X : Drift) : Module.End ℝ V where
  toFun x := mk 0 (covec X (lower x)) (vec X (upper x)) 0
  map_add' x y := by apply parts.injective; simp [upper,lower]
  map_smul' a x := by apply parts.injective; simp [upper,lower]

theorem D_apply (X : Drift) (x : V) : D X x = mk 0 (covec X (lower x)) (vec X (upper x)) 0 := rfl

theorem invariant (X : Drift) : D X vac = 0 := by
  apply parts.injective
  simp only [vac,D_apply,upper_mk,lower_mk,map_zero,parts_mk]
  rfl

theorem skew (X : Drift) (x y : V) : ⟪D X x,y⟫_ℝ + ⟪x,D X y⟫_ℝ = 0 := by
  rw [metric_eq,metric_eq,D_apply,D_apply]
  simp only [bottom_mk,upper_mk,lower_mk,roof_mk,mul_zero,zero_mul]
  rw [form_symm (covec X (lower x)),form_symm (lower x)]
  linarith only [body_skew X (upper x) (lower y),body_skew X (upper y) (lower x)]

#print axioms invariant
#print axioms skew
end ADM.Quantum.ScalarWard.Four
