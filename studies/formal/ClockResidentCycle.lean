import Formal.ClockResidentArray

/-! Compress the sum of the commuting signs to the supported rows.
At fixed lamps and pads, exactly the two adjacent rows contribute.
The loss from the optimal sum is a sum of squared amplitude differences. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Panel
open Finset Axes ComplexConjugate
variable {n : ℕ}

def shift : Legal n ≃ Legal n where
  toFun a := ⟨turn a.val,(count_turn _).trans a.property⟩
  invFun a := ⟨turn.symm a.val,by
    rw [Good,← count_turn (turn.symm a.val),Equiv.apply_symm_apply]; exact a.property⟩
  left_inv a := Subtype.ext (turn.symm_apply_apply a.val)
  right_inv a := Subtype.ext (turn.apply_symm_apply a.val)

abbrev Wave (n : ℕ) := Legal n → ℂ

def slice (f : V n) (u : Data n) : Wave n := fun a => f (row plain (a,u))

variable [NeZero n]
def loss (g : Wave n) := ∑ a, Complex.normSq (g a - g (shift a))

theorem expand (g : Wave n) :
    (∑ a, (conj (g a) * (g (shift a) + g (shift.symm a))).re) =
      2 * Law.mass g - loss g := by
  have e : (∑ a, (conj (g a) * g (shift.symm a)).re) =
      ∑ a, (conj (g a) * g (shift a)).re := by
    rw [← Equiv.sum_comp shift (fun a => (conj (g a) * g (shift.symm a)).re)]
    exact sum_congr rfl fun a _ => by simp [Complex.mul_re,mul_comm]
  have k : 2 * Law.mass g = ∑ a, (Complex.normSq (g a) + Complex.normSq (g (shift a))) := by
    rw [sum_add_distrib,Equiv.sum_comp shift (fun a => Complex.normSq (g a)),two_mul,Law.mass]
  simp only [mul_add,Complex.add_re,sum_add_distrib,e]
  rw [k,loss,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp [Complex.mul_re,Complex.normSq_apply]
  ring

theorem total_mass (f : V n) (hf : Supported plain f) :
    Law.mass f = ∑ u, Law.mass (slice f u) := by
  rw [Law.mass,sum_rows plain _ (fun z h => by simp [hf z h]),Fintype.sum_prod_type,sum_comm]
  rfl

variable (h : 2 ≤ n)
include h

theorem two_terms (f : V n) (hf : Supported plain f) (u : Data n) (a : Legal n) :
    (∑ i : Fin n, (fixed i).O f (row plain (a,u))) =
      (q:ℂ) * (slice f u (shift a) + slice f u (shift.symm a)) := by
  obtain ⟨k,hk⟩ := card_eq_one.mp a.property
  have e (i : Fin n) : (fixed i).O f (row plain (a,u)) =
      (if i = k then (q:ℂ) * slice f u (shift a) else 0) +
      (if i = back k then (q:ℂ) * slice f u (shift.symm a) else 0) := by
    rw [row,paired_value hf (fixed i) _ _ i rfl (fun b t => plain_dark b t i),
      if_pos (faithful _ _ _)]
    obtain ⟨x,y⟩ := on_fault h a.val k hk
    rw [link,if_pos ((gate_iff h hk k).mpr (Or.inl rfl))] at x
    rw [link,if_pos ((gate_iff h hk (back k)).mpr (Or.inr rfl))] at y
    by_cases t : i = k
    · subst i
      simp [slice,row,shift,Ne.symm (sep h k).1,x]
    by_cases v : i = back k
    · subst i
      simp [slice,row,shift,(sep h k).1,y]
    have no : ¬ Good (StillGround.flip i a.val) := by
      rw [Parity.active h i a,gate_iff h hk]
      simp [t,v]
    have zero := hf (StillGround.flip i a.val,u,plain (StillGround.flip i a.val) u)
      (by rw [Ne,valid]; simp [no])
    simp [zero,t,v]
  simp [e,sum_add_distrib,mul_add]

theorem identity (f : V n) (hf : Supported plain f) :
    score f = q * (2 * Law.mass f - ∑ u, loss (slice f u)) := by
  simp only [score,Law.inner,Complex.re_sum]
  rw [sum_comm,sum_rows plain _ (fun z k => by simp [hf z k]),Fintype.sum_prod_type,
    sum_comm,total_mass f hf,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← expand,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← Complex.re_sum,← mul_sum,two_terms h f hf u a,← mul_assoc,mul_comm _ (q:ℂ),mul_assoc,
    Complex.re_ofReal_mul]
  rfl

end ClockNetwork.Resident.Ring.Panel
