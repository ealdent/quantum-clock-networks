import SliceWeylCompensateBase

/-! # Cancel each momentum component with unit-frequency axis quanta -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick.Infinite (neutral)

/-- Opposite sign to the charge component. The case zero uses zero copies. -/
def axisMode (i : Fin 3) (n : ℤ) : Momentum :=
  Pi.single i (if n < 0 then 1 else -1)

theorem axisMode_nonzero (i : Fin 3) (n : ℤ) : axisMode i n ≠ 0 := by
  intro he
  have h := congrFun he i
  simp only [axisMode,Pi.single_eq_same,Pi.zero_apply] at h
  split at h <;> norm_num at h

theorem axisMode_axis (i : Fin 3) (n : ℤ) : isAxis (axisMode i n) :=
  ⟨i,fun _ h => Pi.single_eq_of_ne h _⟩

theorem axisMode_omega (i : Fin 3) (n : ℤ) : omega (axisMode i n) = 1 := by
  unfold omega
  rw [Finset.sum_eq_single i]
  · simp only [axisMode,Pi.single_eq_same]
    split <;> norm_num
  · intro j _ hj
    simp [axisMode,Pi.single_eq_of_ne hj]
  · simp

def axisCopies (i : Fin 3) (n : ℤ) : Occ :=
  Multiset.replicate n.natAbs (code (axisMode i n,0))

def reference (P : Momentum) : Occ := ∑ i, axisCopies i (P i)

theorem reference_mode {P : Momentum} {k : Momentum} (hk : k ∈ reference P) :
    ∃ i, code.symm k = (axisMode i (P i),0) := by
  obtain ⟨i,_,h⟩ := Multiset.mem_sum.mp hk
  obtain ⟨_,he⟩ := Multiset.mem_replicate.mp h
  exact ⟨i,he.symm ▸ code.symm_apply_apply _⟩

theorem axisCopies_charge (i j : Fin 3) (n : ℤ) :
    charge (axisCopies i n) j = if j = i then -n else 0 := by
  simp only [charge,axisCopies,Multiset.map_replicate,code.symm_apply_apply,
    Multiset.sum_replicate,Pi.smul_apply,nsmul_eq_mul,Int.natCast_natAbs,axisMode,Pi.single_apply]
  by_cases he : j = i
  · rw [if_pos he,if_pos he]
    split
    · rename_i hn
      rw [abs_of_neg hn,mul_one]
    · rename_i hn
      rw [abs_of_nonneg (le_of_not_gt hn),mul_neg_one]
  · simp [he]

theorem axisCopies_total (i : Fin 3) (n : ℤ) :
    total (axisCopies i n) = |(n:ℝ)| := by
  simp [total,axisCopies,axisMode_omega,Multiset.sum_replicate,nsmul_eq_mul,
    Nat.cast_natAbs,Int.cast_abs]

theorem charge_add (μ ν : Occ) : charge (μ+ν) = charge μ + charge ν := by
  simp [charge,Multiset.map_add]

theorem total_add (μ ν : Occ) : total (μ+ν) = total μ + total ν := by
  simp [total,Multiset.map_add]

theorem reference_charge (P : Momentum) : charge (reference P) = -P := by
  let c : Occ →+ Momentum := ⟨⟨charge,by simp [charge]⟩,charge_add⟩
  change c (∑ i, axisCopies i (P i)) = -P
  rw [map_sum]
  funext j
  rw [Finset.sum_apply]
  change ∑ i, charge (axisCopies i (P i)) j = -P j
  simp [axisCopies_charge]

theorem reference_total (P : Momentum) : total (reference P) = ∑ i, |(P i : ℝ)| := by
  let c : Occ →+ ℝ := ⟨⟨total,by simp [total]⟩,total_add⟩
  change c (∑ i, axisCopies i (P i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => axisCopies_total i _

theorem reference_card (P : Momentum) : (reference P).card = ∑ i, (P i).natAbs := by
  simp [reference,Multiset.card_sum,axisCopies]

def dress (μ : Occ) : Occ := μ + reference (charge μ)

def price (μ : Occ) : ℝ := total μ + ∑ i, |(charge μ i : ℝ)|

theorem dress_charge (μ : Occ) : charge (dress μ) = 0 := by
  rw [dress,charge_add,reference_charge,add_neg_cancel]

theorem dress_total (μ : Occ) : total (dress μ) = price μ := by
  rw [dress,total_add,reference_total,price]

theorem dress_card (μ : Occ) :
    (dress μ).card = μ.card + ∑ i, (charge μ i).natAbs := by
  rw [dress,Multiset.card_add,reference_card]

theorem dress_noZero {μ : Occ} (h : AxisFree μ) : ¬HasZero (dress μ) := by
  rintro ⟨k,hk,hz⟩
  rcases Multiset.mem_add.mp hk with hk|hk
  · exact h.noZero ⟨k,hk,hz⟩
  · obtain ⟨i,hi⟩ := reference_mode hk
    rw [hi] at hz
    exact axisMode_nonzero i _ hz

open scoped Classical in
def strip (μ : Occ) : Occ := μ.filter (fun k => ¬isAxis (code.symm k).1)

theorem strip_dress {μ : Occ} (h : AxisFree μ) : strip (dress μ) = μ := by
  classical
  rw [strip,dress,Multiset.filter_add,Multiset.filter_eq_self.mpr h,
    Multiset.filter_eq_nil.mpr,add_zero]
  intro k hk
  obtain ⟨i,hi⟩ := reference_mode hk
  rw [hi]
  exact fun hn => hn (axisMode_axis i _)

def packOcc (μ : {μ : Occ // AxisFree μ}) : Occ := dress μ.val

theorem packOcc_injective : Function.Injective packOcc := by
  intro μ ν h
  apply Subtype.ext
  exact (strip_dress μ.property).symm.trans ((congrArg strip h).trans (strip_dress ν.property))

theorem dress_zero : dress 0 = 0 := by
  simp [dress,charge,reference,axisCopies]

#print axioms reference_charge
#print axioms dress_total
#print axioms dress_card
#print axioms dress_noZero
#print axioms packOcc_injective
end ADM.Slice.Tidal.Fock
