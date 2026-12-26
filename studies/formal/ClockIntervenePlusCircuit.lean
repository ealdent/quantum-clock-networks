import Formal.ClockIntervenePlusFlag
import Formal.ClockIntervenePlusLaw

/-! Implement the two local writers and then turn both arms without measuring any flag. The answer device remains isolated from the flags. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Filter
open scoped Classical
variable {I : Type}
open Bridge

def flags : Question 2 ≃ Flags := Equiv.prodCongr finTwoEquiv finTwoEquiv
def ok := flags.symm both

def capture (m : ℕ) : Send (Question m) (Question 2 × Question m) Unit :=
  fun i x _ => mark i (flags x.1,x.2)

theorem captures [NeZero m] : Isometry (capture m) := by
  intro i j
  rw [← marked i j]
  refine Fintype.sum_equiv (Equiv.prodCongr flags (Equiv.refl _)) _ _ fun z => ?_
  simp [capture]
  rfl

def regroup (A : Type) (m : ℕ) :
    (Question 2 × Question m × A) ≃ (A × Question 2 × Question m) :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _)

def flagsWritten (R : Table (Question m × A)) :=
  port (regroup A m) (emit (port (Equiv.prodComm _ _) R) (capture m))

def lateState (H K : A → ℝ) (t : ℝ) (R : Table (Question m × A)) :=
  Pulse.kick (fun x => gate H K t x.2) (flagsWritten R)

theorem passive {R : Table (Question m × A)} {L : A → ℝ}
    (s : Invariant (ignoreLabel L) R) (H K : A → ℝ) (t : ℝ) :
    Invariant (fun x => L x.2.2) (lateState H K t R) := by
  rintro ⟨i,q,x⟩ ⟨j,w,y⟩ h
  simp only [lateState,Pulse.kick,flagsWritten,port,regroup,
    Equiv.trans_apply,Equiv.prodComm_apply,Equiv.prodAssoc_symm_apply,Prod.swap,emit]
  have z (u v) := s (u,x) (v,y) h
  simp only [z,zero_mul,sum_const_zero,mul_zero]

theorem green (H K : A → ℝ) (t : ℝ) (R : Table (Question m × A)) :
    block (lateState H K t R) ok = applyGate H K t (applyBoth R) := by
  funext x y
  simp only [block,lateState,Pulse.kick,applyGate,flagsWritten,port,regroup,
    Equiv.trans_apply,Equiv.prodComm_apply,Equiv.prodAssoc_symm_apply,Prod.swap,emit,
    Fintype.sum_unique,capture,ok,Equiv.apply_symm_apply]
  simp only [applyBoth,mark,both,mul_assoc]

theorem relabel_state [Fintype A] [Fintype B] (e : A ≃ B) {ρ : Table B}
    (s : State ρ) : State (port e ρ) :=
  ⟨(Fintype.sum_equiv e _ _ (fun _ => rfl)).trans s.one,lift_pos s.gram e⟩

theorem late_valid [Fintype A] [NeZero m] {R : Table (Question m × A)}
    (s : State R) (H K : A → ℝ) (t : ℝ) : State (lateState H K t R) :=
  Pulse.valid (fun _ => Pulse.wave_unit _) (relabel_state _
    (emit_state (relabel_state _ s) captures))
end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
