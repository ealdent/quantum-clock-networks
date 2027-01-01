import ScaleTTKernel
import BargmannCutoff

/-! # Translation momentum of circular occupations -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}

def component (j : I) (i : Mode S) : ℝ :=
  if i.2 then i.1.val.1.val j else -(i.1.val.1.val j : ℝ)

def momentum (μ : Occ S) : Vec ℝ := fun j => (μ.map (component j)).sum

@[simp] theorem momentum_zero : momentum (0 : Occ S) = 0 := by
  funext j
  simp [momentum]

@[simp] theorem momentum_cons (i : Mode S) (μ : Occ S) (j : I) :
    momentum (i ::ₘ μ) j = component j i + momentum μ j := by simp [momentum]

theorem momentum_pair (i : ↥S) : momentum ({(i,true),(i,false)} : Occ S) = 0 := by
  funext j
  change momentum ((i,true) ::ₘ (i,false) ::ₘ 0) j = 0
  rw [momentum_cons,momentum_cons,momentum_zero]
  simp [component]

theorem labels_charge (j : I) (μ ν : Occ S) :
    charge (component j) (labels μ ν) = momentum ν j - momentum μ j := by
  have h (m : Occ S) : (m.toList.map (component j)).sum = momentum m j := by
    rw [momentum,← Multiset.coe_toList m,Multiset.map_coe,Multiset.sum_coe,
      Multiset.coe_toList]
  rw [labels,charge_append]
  simp only [charge,List.map_map,Function.comp_def,Bool.false_eq_true,if_true,if_false]
  have flip_sum (w : List (Mode S)) :
      (w.map fun x => -component j x).sum = -(w.map (component j)).sum := by
    induction w with
    | nil => simp
    | cons x w ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  change (μ.toList.map fun x => -component j x).sum + (ν.toList.map (component j)).sum = _
  rw [flip_sum,h,h]
  ring

#print axioms momentum_pair
#print axioms labels_charge

end ADM.Quantum.ScaleTT
