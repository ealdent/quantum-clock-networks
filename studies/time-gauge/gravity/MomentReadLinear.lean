import MomentReadBase

/-! # Complex linearity and the shifted index relation -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Filter HJ
open scoped Topology Polynomial
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2130


variable (α : ℂ) {z : Q} {p q : ℕ → Wave}

theorem readPower_zero (z : Q) : readPower α z 0 = 0 := by
  by_cases hz : ShapeTime.Regular z
  · apply tendsto_nhds_unique (readPower_limit α hz (Order.tower Order.invariantRatio).zero_mem)
    simp only [Pi.zero_apply,w_zero,mul_zero,Finsupp.sum,Finset.sum_const_zero]
    exact tendsto_const_nhds
  · exact readPower_irregular α hz 0

theorem readPower_add (hz : ShapeTime.Regular z)
    (hp : p ∈ Order.tower Order.invariantRatio) (hq : q ∈ Order.tower Order.invariantRatio) :
    readPower α z (p+q) = readPower α z p + readPower α z q := by
  apply tendsto_nhds_unique (readPower_limit α hz ((Order.tower _).add_mem hp hq))
  simp only [Pi.add_apply,w_add,mul_add,Finsupp.sum_add]
  exact (readPower_limit α hz hp).add (readPower_limit α hz hq)

theorem readPower_smul (hz : ShapeTime.Regular z) (c : ℂ)
    (hp : p ∈ Order.tower Order.invariantRatio) :
    readPower α z (c • p) = c * readPower α z p := by
  apply tendsto_nhds_unique (readPower_limit α hz ((Order.tower _).smul_mem c hp))
  refine ((readPower_limit α hz hp).const_mul c).congr' (Eventually.of_forall fun n => ?_)
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro j _
  rw [Pi.smul_apply,w_smul,mul_left_comm]

/-- Linear on the submodule, including the zero convention off the chart. -/
def readLinear (z : Q) : ↥(Order.tower Order.invariantRatio) →ₗ[ℂ] ℂ where
  toFun p := readPower α z p.val
  map_add' p q := by
    by_cases hz : ShapeTime.Regular z
    · exact readPower_add α hz p.property q.property
    · simp only [readPower_irregular α hz,zero_add]
  map_smul' c p := by
    by_cases hz : ShapeTime.Regular z
    · exact readPower_smul α hz c p.property
    · simp only [readPower_irregular α hz,smul_zero]

theorem readPower_sub (hz : ShapeTime.Regular z)
    (hp : p ∈ Order.tower Order.invariantRatio) (hq : q ∈ Order.tower Order.invariantRatio) :
    readPower α z (p-q) = readPower α z p - readPower α z q := by
  rw [sub_eq_add_neg,←neg_one_smul ℂ q,readPower_add α hz hp ((Order.tower _).smul_mem _ hq),
    readPower_smul α hz _ hq,neg_one_mul,sub_eq_add_neg]

theorem readPower_shift (hz : ShapeTime.Regular z)
    (hp : p ∈ Order.tower Order.invariantRatio) :
    readPower α z (Order.Family.shift α p) = 0 := by
  obtain ⟨a,b,ha,hy⟩ := ratio_bounds hz
  apply tendsto_nhds_unique (readPower_limit α hz (Order.tower_family_index _ α p hp))
  exact tower_shift hp α z ha hy _ (uniform α ha)

#print axioms readPower_zero
#print axioms readPower_add
#print axioms readPower_smul
#print axioms readLinear
#print axioms readPower_sub
#print axioms readPower_shift
end ADM.Quantum.Response.Mellin
