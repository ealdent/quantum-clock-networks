import TorusSignalTensor
import TorusAntiWickPhysical

/-! # Four normalized translation-neutral occupations -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
variable (g : Fin 5) (j : Site)

def pairOcc : AllOcc := Gaussian.pos j ::ₘ Gaussian.neg j ::ₘ 0

def slot (h p : Bool) : AllOcc :=
  (if h then (.inl g : AllMode) ::ₘ 0 else 0) + (if p then pairOcc j else 0)

theorem slot_allowed (h p : Bool) : momentum (slot g j h p) = 0 := by
  funext i
  cases h <;> cases p <;> simp [momentum,slot,pairOcc,component,Gaussian.pos,Gaussian.neg]

theorem slot_ne (p q : Bool) : slot g j true p ≠ slot g j false q := by
  intro he
  have ha := Multiset.mem_of_le (le_of_eq he) (show (.inl g : AllMode) ∈ slot g j true p by
    simp [slot])
  cases q <;> simp [slot,pairOcc,Gaussian.pos,Gaussian.neg] at ha

def state (h p : Bool) : neutral := ket _ (slot_allowed g j h p)

theorem state_unit (h p : Bool) : ‖state g j h p‖ = 1 := ket_unit _ _

theorem state_orthogonal (p q : Bool) :
    ⟪state g j true p,state g j false q⟫_ℂ = 0 :=
  (basis AllMode).orthonormal.2 (slot_ne g j p q)

theorem slot_coeff (h p : Bool) (z : Labels) :
    coeff (slot g j h p) z = (if h then shear g z else 1) *
      (if p then plus j z * minus j z else 1) := by
  have hf : factorials (slot g j h p) = 1 := by
    cases h <;> cases p <;> simp [slot,pairOcc,Gaussian.pos,Gaussian.neg,factorials,
      Multiset.count_cons,Finset.prod_insert]
  rw [coeff,hf]
  cases h <;> cases p <;> simp [slot,pairOcc,Gaussian.pos,Gaussian.neg,
    Bargmann.mono,shear,plus,minus]
  ring

#print axioms state_orthogonal
#print axioms slot_coeff
end ADM.Quantum.AntiWick.Infinite.Signal
