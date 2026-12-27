import Formal.ClockResidentCompanion
import Formal.ClockResidentTotal

/-! Test a claim of a legal earlier mask against the full panel.
Both orientations are accepted. The purported earlier mask may use
even the hidden input and an arbitrary correlated extra register. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Panel
open Finset Axes
variable {n : ℕ} [NeZero n] {R : Type} [Fintype R] (h : 2 ≤ n)

omit [NeZero n] in
include h in
theorem adjacent (a b : Legal n) :
    Cell.One a.val b.val ↔ a = shift b ∨ a = shift.symm b := by
  constructor
  · rintro ⟨i,hi⟩
    have good : Good (StillGround.flip i a.val) := hi ▸ b.property
    obtain ⟨k,hk⟩ := card_eq_one.mp a.property
    obtain ⟨x,y⟩ := on_fault h a.val k hk
    have gateOn := (Parity.active h i a).mp good
    have t : b.val = link i a.val := by rwa [link,if_pos gateOn]
    rcases (gate_iff h hk i).mp gateOn with rfl|rfl
    · right
      exact (shift.apply_eq_iff_eq_symm_apply).mp (Subtype.ext (x.trans t.symm))
    · left
      have e : shift.symm a = b := Subtype.ext (y.trans t.symm)
      rw [← e,Equiv.apply_symm_apply]
  · rintro (rfl|rfl)
    · simpa only [show (shift b).val = turn b.val from rfl,Equiv.symm_apply_apply] using
        Parity.move_one h turn.symm (Or.inr rfl) (shift b).val (shift b).property
    · simpa only [show (shift.symm b).val = turn.symm b.val from rfl,Equiv.apply_symm_apply] using
        Parity.move_one h turn (Or.inl rfl) (shift.symm b).val (shift.symm b).property

variable (F : R → V n) (b : R → Data n → Legal n)
def receipt := ∑ r, ∑ u, ∑ a : Legal n,
  if Cell.One a.val (b r u).val then Complex.normSq (slice (F r) u a) else 0

theorem recorded (hf : ∀ r, Supported plain (F r)) (B : R → Legal n) :
    Parity.neighbours F (fun r => (B r).val) = receipt F (fun r _ => B r) := by
  refine sum_congr rfl fun r _ => ?_
  rw [sum_rows plain _ (fun z k => by simp [hf r z k]),Fintype.sum_prod_type,sum_comm]
  rfl

include h
theorem both : receipt F b = exactMask F (fun r u => shift (b r u)) +
    exactMask F (fun r u => shift.symm (b r u)) := by
  simp only [receipt,exactMask,← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun u _ => ?_
  have ne : shift (b r u) ≠ shift.symm (b r u) :=
    fun e => (alternatives h _ (b r u).property).2.2 (congrArg Subtype.val e)
  let T := ({shift (b r u),shift.symm (b r u)} : Finset (Legal n))
  simp only [adjacent h,show ∀ v, (v = shift (b r u) ∨ v = shift.symm (b r u)) ↔ v ∈ T by
    intro v; simp [T]]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp [T,ne]

variable (hf : ∀ r, Supported plain (F r))
include hf
theorem bound :
    (receipt F b - Parity.mass F / n)^2 ≤ deficit F * (4*Parity.mass F - deficit F) := by
  have k := Trace.disc (deficit F) (4*Parity.mass F - deficit F)
      (2*(receipt F b - Parity.mass F / n)) (fun x y => by
    rw [both h]
    have e : Parity.mass F / n = 2 * (Parity.mass F / (2*n)) := by
      rw [div_mul_eq_div_div_swap,mul_div_cancel₀ _ (by norm_num)]
    rw [e]
    linarith only [costs F h hf (fun r u => shift (b r u)) x y,
      costs F h hf (fun r u => shift.symm (b r u)) x y])
  linarith only [k]

theorem ideal (top : signs F = 2*q*Parity.mass F) :
    receipt F b = Parity.mass F / n := by
  have z : deficit F = 0 := by
    apply (mul_eq_zero.mp (show q * deficit F = 0 from by linarith [account F h hf])).resolve_left
    exact q_pos.ne'
  have v := bound h F b hf
  rw [z] at v
  nlinarith

omit hf in
theorem original :
    signs (fun _ : Unit => ray (plain (n := n)) 1) =
      2*q*Parity.mass (fun _ : Unit => ray (plain (n := n)) 1) := by
  simp [signs,score,Parity.unselected h,Parity.mass,Parity.ground_mass]
  ring

end ClockNetwork.Resident.Ring.Panel
