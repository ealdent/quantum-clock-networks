import Formal.ClockOverlapHamiltonian

/-! Optional identifications of whole rows. They preserve the local
operator as well as every allowed invariant and every ground vector.
The static equations contain no choice to apply a permutation. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open Resident
open Resident.Ring (Mask)
variable {n : ℕ}

def lift (e : Mask n ≃ Mask n) : Word n ≃ Word n where
  toFun x := {x with flags := e x.flags}
  invFun x := {x with flags := e.symm x.flags}
  left_inv x := by simp
  right_inv x := by simp

theorem identical (h : 2 ≤ n) (e : Mask n ≃ Mask n) {X : Type} {f : Word n → X}
    (k : Invariant One f) : f ∘ lift e = f := by
  obtain ⟨_,t⟩ := (single_class h f).mp k
  funext x
  rw [Function.comp_apply,t,t x]
  rfl

theorem fixed_wave (e : Mask n ≃ Mask n) {f : Word n → ℂ}
    (k : (device n).Fit f) : f ∘ lift e = f := by
  obtain ⟨_,t⟩ := (fits f).mp k
  funext x
  rw [Function.comp_apply,t,t x]
  rfl

def Symmetry (e : Mask n ≃ Mask n) :=
  ∀ f, (device n).H (f ∘ lift e) = (device n).H f ∘ lift e

def relabel (s : Fin n ≃ Fin n) : Knob n ≃ Knob n where
  toFun p := (if p.2 = none then s p.1 else p.1,p.2)
  invFun p := (if p.2 = none then s.symm p.1 else p.1,p.2)
  left_inv p := by obtain ⟨i,_|b⟩ := p <;> simp
  right_inv p := by obtain ⟨i,_|b⟩ := p <;> simp

theorem symmetry (e : Mask n ≃ Mask n) (s : Fin n ≃ Fin n)
    (k : ∀ i a, e (StillGround.flip (s i) a) = StillGround.flip i (e a)) :
    Symmetry e := by
  intro f
  funext x
  have eq (p : Knob n) :
      (device n).P (relabel s p) (f ∘ lift e) x = (device n).P p f (lift e x) := by
    obtain ⟨i,_ | (_|_)⟩ := p <;> simp [Law.P,device,relabel,compareCell,lift,k]
  simp only [Law.H,Function.comp_apply,device,Nat.cast_zero,zero_mul,zero_add]
  exact (Equiv.sum_comp (relabel s) (fun p => (device n).P p (f ∘ lift e) x)).symm.trans
    (Finset.sum_congr rfl fun p _ => eq p)

theorem reverse {e : Mask n ≃ Mask n} (k : Symmetry e) : Symmetry e.symm := by
  intro f
  have u : f ∘ lift e.symm ∘ lift e = f := by funext x; simp [lift]
  have w := k (f ∘ lift e.symm)
  rw [Function.comp_assoc,u] at w
  funext x
  have t := congrFun w (lift e.symm x)
  change _ = (device n).H (f ∘ lift e.symm) (lift e (lift e.symm x)) at t
  rw [show lift e (lift e.symm x) = x from (lift e).apply_symm_apply x] at t
  exact t.symm

theorem old_rotation : Symmetry (Ring.turn (n := n)) := by
  apply symmetry _ Ring.rotation
  intro i a
  funext j
  have eq : Ring.back j = Ring.back i ↔ j = i := Ring.rotation.injective.eq_iff
  simp only [Ring.turn,Ring.rotation,Equiv.coe_fn_mk,StillGround.flip,eq]
  split <;> simp

end ClockNetwork.Overlap.Wire
