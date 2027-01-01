import ClockFlow.CostBlocks
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The end of each chain determines every successive entry.
Only Hermiticity and fixing the flat line are required. -/
noncomputable section
namespace ClockFlow.Rungs
open Finset
open scoped ComplexConjugate
variable {d N : ℕ}

structure Pattern (d N : ℕ) where
  x : Fin N → Fin N → ℂ
  pos : 0 < d
  symm : ∀ i j, x i j = conj (x j i)
  flat : ∀ i, ∑ j, x i j = 1
  band : ∀ i j, x i j ≠ 0 → i.val+d=j.val ∨ j.val+d=i.val

namespace Pattern
variable (F : Pattern d N)

def step (j : ℕ) : ℂ :=
  if h : j+d < N then F.x ⟨j,by omega⟩ ⟨j+d,h⟩ else 0

theorem locate (i j : Fin N) :
    F.x i j = (if i.val+d=j.val then F.step i.val else 0) +
      (if j.val+d=i.val then conj (F.step j.val) else 0) := by
  have p := F.pos
  by_cases e : i.val+d=j.val
  · have a : i.val+d<N := by omega
    simp only [if_pos e,if_neg (show j.val+d≠i.val by omega),add_zero,step,dif_pos a]
    exact congrArg (F.x i) (Fin.ext e.symm)
  rw [if_neg e,zero_add]
  by_cases g : j.val+d=i.val
  · have b : j.val+d<N := by omega
    rw [if_pos g,F.symm,step,dif_pos b]
    exact congrArg conj (congrArg (F.x j) (Fin.ext g.symm))
  rw [if_neg g]
  by_contra w
  exact (F.band i j w).elim e g

theorem forward (i : Fin N) :
    (∑ j : Fin N, if i.val+d=j.val then F.step i.val else 0) = F.step i.val := by
  by_cases h : i.val+d<N
  · rw [sum_eq_single (⟨i.val+d,h⟩ : Fin N)]
    · simp
    · intro j _ ne
      exact if_neg (fun x => ne (Fin.ext x.symm))
    · simp
  simp [step,h]

theorem backward (i : Fin N) :
    (∑ j : Fin N, if j.val+d=i.val then conj (F.step j.val) else 0) =
    if d ≤ i.val then conj (F.step (i.val-d)) else 0 := by
  split_ifs with h
  · rw [sum_eq_single (⟨i.val-d,by omega⟩ : Fin N)]
    · simp [Nat.sub_add_cancel h]
    · intro j _ ne
      exact if_neg (fun x => ne (Fin.ext (by simp; omega)))
    · simp
  exact sum_eq_zero fun j _ => if_neg (by omega)

theorem recurrence (j : ℕ) (h : j<N) :
    F.step j + (if d ≤ j then conj (F.step (j-d)) else 0) = 1 := by
  let i : Fin N := ⟨j,h⟩
  have e := F.flat i
  simp only [F.locate,sum_add_distrib] at e
  rw [F.forward i,F.backward i] at e
  exact e

theorem unique (j : ℕ) (h : j<N) : F.step j = if low d j then 1 else 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have p := F.pos
    have e := F.recurrence j h
    split_ifs at e with g
    · rw [ih (j-d) (by omega) (by omega)] at e
      have r := add_d p (j-d)
      rw [Nat.sub_add_cancel g] at r
      by_cases l : low d (j-d)
      · simp [l] at e r
        simp [r,e]
      simp [l] at e r
      simp [r,e]
    simp [first (show j<d by omega)]
    simpa using e

include F in
theorem divides : 2*d ∣ N := by
  apply complete F.pos
  intro j h l
  by_contra u
  have e := F.unique j h
  simp [step,u,l] at e

theorem forced (i j : Fin N) : F.x i j = if partner d i.val = j.val then 1 else 0 := by
  have p := F.pos
  rw [F.locate,F.unique i.val i.isLt,F.unique j.val j.isLt]
  by_cases a : i.val+d=j.val
  · by_cases l : low d i.val
    · simp [partner,l,a,show j.val+d≠i.val by omega]
    simp [partner,l,a,show j.val+d≠i.val by omega,show i.val-d≠j.val by omega]
  by_cases b : j.val+d=i.val
  · have r := add_d p j.val
    rw [b] at r
    by_cases l : low d j.val
    · simp [partner,r,l,a,b,show i.val-d=j.val by omega]
    simp [partner,r,l,a,b]
  have g : partner d i.val ≠ j.val := by
    unfold partner
    split_ifs with w
    · exact a
    have : ¬ i.val<d := fun u => w (first u)
    omega
  simp [a,b,g]

end Pattern
end ClockFlow.Rungs
