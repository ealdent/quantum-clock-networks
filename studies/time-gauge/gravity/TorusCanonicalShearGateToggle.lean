import TorusGravitonOpSeats
import TorusMotionFlowReadout
import TorusQuadraticInstruments

/-! # An exactly neutral two-level excitation in a real TT pair
Parity of the smaller population alternates under addition of a balanced pair.
Every charge sector and every initial population is covered. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable (i : Site) (μ : AllOcc)

def pairs : ℕ := min (μ.count (left i)) (μ.count (right i))

def push : AllOcc := left i ::ₘ right i ::ₘ μ

def toggle : AllOcc :=
  if pairs i μ % 2 = 0 then push i μ else (μ.erase (left i)).erase (right i)

def sign : ℂ := if pairs i μ % 2 = 0 then 1 else -1

theorem pairs_push : pairs i (push i μ) = pairs i μ + 1 := by
  simp only [pairs,push,Multiset.count_cons_self,Multiset.count_cons_of_ne (distinct i),
    Multiset.count_cons_of_ne (distinct i).symm]
  omega

theorem push_charge : momentum (push i μ) = momentum μ := by
  funext j
  simp [momentum,push,left,right,AntiWick.Infinite.component]

theorem toggle_up (h : pairs i μ % 2 = 0) : toggle i μ = push i μ := if_pos h

theorem toggle_down (h : pairs i μ % 2 = 0) : toggle i (push i μ) = μ := by
  rw [toggle,pairs_push,if_neg (by omega)]
  simp [push]

theorem pairs_cases :
    (pairs i μ % 2 = 0 ∧ toggle i μ = push i μ) ∨
    ∃ ν, pairs i ν % 2 = 0 ∧ μ = push i ν := by
  by_cases h : pairs i μ % 2 = 0
  · exact Or.inl ⟨h,toggle_up i μ h⟩
  right
  have hp : 0 < pairs i μ := by omega
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hp
  obtain ⟨ν,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp hl)
  rw [Multiset.count_cons_of_ne (distinct i).symm] at hr
  obtain ⟨ν,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp hr)
  refine ⟨ν,?_,rfl⟩
  change pairs i (push i ν) % 2 ≠ 0 at h
  rw [pairs_push] at h
  omega

theorem toggle_toggle : toggle i (toggle i μ) = μ := by
  rcases pairs_cases i μ with ⟨h,e⟩|⟨ν,h,rfl⟩
  · rw [e,toggle_down i μ h]
  · rw [toggle_down i ν h,toggle_up i ν h]

theorem sign_toggle : sign i (toggle i μ) = -sign i μ := by
  rcases pairs_cases i μ with ⟨h,e⟩|⟨ν,h,rfl⟩
  · rw [e,sign,sign,pairs_push,if_neg (by omega),if_pos h]
  · rw [toggle_down i ν h,sign,sign,pairs_push,if_pos h,if_neg (by omega),neg_neg]

theorem sign_square : sign i μ * sign i μ = 1 := by unfold sign; split <;> simp

theorem sign_norm : ‖sign i μ‖ = 1 := by unfold sign; split <;> simp

theorem toggle_charge : momentum (toggle i μ) = momentum μ := by
  rcases pairs_cases i μ with ⟨_,e⟩|⟨ν,h,rfl⟩
  · rw [e,push_charge]
  · rw [toggle_down i ν h,push_charge]

theorem toggle_budget : (toggle i μ).card ≤ μ.card + 2 := by
  rcases pairs_cases i μ with ⟨_,e⟩|⟨ν,h,rfl⟩
  · simp [e,push]
  · rw [toggle_down i ν h]; simp only [push,Multiset.card_cons]; omega

variable {i μ} {k : AllMode}

theorem pairs_cons (hl : k ≠ left i) (hr : k ≠ right i) (μ : AllOcc) :
    pairs i (k ::ₘ μ) = pairs i μ := by
  rw [pairs,pairs,Multiset.count_cons_of_ne hl.symm,Multiset.count_cons_of_ne hr.symm]

theorem sign_cons (hl : k ≠ left i) (hr : k ≠ right i) (μ : AllOcc) :
    sign i (k ::ₘ μ) = sign i μ := by rw [sign,sign,pairs_cons hl hr]

theorem toggle_cons (hl : k ≠ left i) (hr : k ≠ right i) (μ : AllOcc) :
    toggle i (k ::ₘ μ) = k ::ₘ toggle i μ := by
  rw [toggle,toggle,pairs_cons hl hr]
  split
  · rw [push,push,Multiset.cons_swap (right i) k,Multiset.cons_swap (left i) k]
  · rw [Multiset.erase_cons_tail μ hl,Multiset.erase_cons_tail _ hr]

def swap (i : Site) : Equiv.Perm AllOcc :=
  ⟨toggle i,toggle i,toggle_toggle i,toggle_toggle i⟩

#print axioms toggle_toggle
#print axioms toggle_charge
#print axioms sign_toggle
#print axioms toggle_cons
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
