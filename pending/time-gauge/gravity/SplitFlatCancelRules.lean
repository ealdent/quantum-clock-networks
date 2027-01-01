import SplitFlatCancelBase

/-! # Periodic differences and products about a homogeneous background -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat
variable {n : ℕ}

def ConstantAtFlat (n : ℕ) (e : E) : Prop :=
  ∀ s : Cell n, read (diagStep n) s e = read (diagStep n) 0 e

/-- The value vanishes at each site. The first variation vanishes after summing sites. -/
structure Cancels (n : ℕ) (e : E) : Prop where
  value : ∀ s : Cell n, read (diagStep n) s e = 0
  linear : ∀ v : Raw n, ∑ s, firstVariation v s e = 0

namespace Cancels

variable {a b : E}

theorem constant (h : Cancels n a) : ConstantAtFlat n a := by
  intro s
  rw [h.value,h.value]

theorem add (h : Cancels n a) (k : Cancels n b) : Cancels n (.add a b) where
  value s := by rw [read_add,h.value,k.value,add_zero]
  linear v := by simp only [first_add,sum_add_distrib,h.linear,k.linear,add_zero]

theorem sub (h : Cancels n a) (k : Cancels n b) : Cancels n (.sub a b) where
  value s := by rw [read_minus,h.value,k.value,sub_zero]
  linear v := by simp only [first_sub,sum_sub_distrib,h.linear,k.linear,sub_zero]

theorem total {α : Type} [Fintype α] {e : α → E} (h : ∀ i, Cancels n (e i)) :
    Cancels n (.total e) where
  value s := by simp only [read_total,(h _).value,sum_const_zero]
  linear v := by
    simp only [first_total]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => (h i).linear v

theorem mul_left (h : Cancels n b) (ha : ConstantAtFlat n a) : Cancels n (.mul a b) where
  value s := by rw [read_mul,h.value,mul_zero]
  linear v := by
    have he (s : Cell n) := ha s
    simp only [first_mul,h.value,mul_zero,zero_add,he,←mul_sum,h.linear]

theorem half (h : Cancels n a) : Cancels n (.mul (.coeff (ADM.half R)) a) :=
  h.mul_left (fun _ => by rw [read_half,read_half])

theorem zero (n : ℕ) : Cancels n (.coeff 0) where
  value s := by rw [read_coeff,map_zero]
  linear v := by simp only [first_coeff,sum_const_zero]

/-- Translation by either arm permutes every periodic grid, even if the arms coincide. -/
theorem diff (ha : ConstantAtFlat n a) (r : Radius) (i : I) :
    Cancels n (.step (.diff i r) a) where
  value s := by
    rw [read_diff,ha _,ha (s + rot n (-arm i r n)),sub_self,mul_zero]
  linear v := by
    have eq (y : Cell n) : ∑ s, firstVariation v (s+y) a = ∑ s, firstVariation v s a :=
      Equiv.sum_comp (Equiv.addRight y) (fun s => firstVariation v s a)
    simp only [first_diff,←mul_sum,sum_sub_distrib,eq,sub_self,mul_zero]

theorem grid_linear (h : Cancels n a) (v : Raw n) :
    (traced v (grid n a)).eval (diagStep n) = 0 := by
  rw [first_grid,h.linear,mul_zero]

end Cancels

#print axioms ConstantAtFlat
#print axioms Cancels
#print axioms Cancels.constant
#print axioms Cancels.add
#print axioms Cancels.sub
#print axioms Cancels.total
#print axioms Cancels.mul_left
#print axioms Cancels.half
#print axioms Cancels.zero
#print axioms Cancels.diff
#print axioms Cancels.grid_linear

end ADM.Split.FlatPair
