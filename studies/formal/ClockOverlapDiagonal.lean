import Formal.ClockOverlapFlagLaw

/-! An even shorter probe compares the flag across the previous
bond with the flag on the other bank. The reversed seam is fixed
spatial hardware. There are exactly four contributing rows. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

open Resident
open Resident.Ring (Legal coords stripe turn)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n] {B K : Table (Legal n)}

open Resident.Ring (back ahead seam bad)

def mismatch (k : Fin n) (a b : Legal n) := (seam k ^^ a.val (back k)) ≠ b.val k
def prob (k : Fin n) (K : Table (Legal n)) :=
  ∑ i, ∑ j, if mismatch k i j then K i j else 0

theorem detects (h : 2 ≤ n) (a : Legal n) (k : Fin n) :
    mismatch k a (shift.symm a) ↔ Book.site a = k ∨ Book.site a = ahead k := by
  change turn a.val k ≠ turn.symm a.val k ↔ _
  rw [Ring.turn_local,Ring.back_local]
  simp only [Book.localize]
  have ne := (Ring.sep h k).2
  by_cases t : k = Book.site a
  · rw [← t]
    cases a.val k <;> simp [ne]
  by_cases u : ahead k = Book.site a
  · rw [← u]
    cases a.val k <;> simp [Ne.symm ne]
  · simp [t,u,Ne.symm t,Ne.symm u]

theorem four_sites (h : 2 ≤ n) (k : Fin n) (b : Bool) (w : ℝ) :
    (∑ i : Fin n, if mismatch k (coords (b,i)) (shift.symm (coords (b,i))) then w else 0) =
    w + w := by
  have p (i : Fin n) : mismatch k (coords (b,i)) (shift.symm (coords (b,i))) ↔
      i = k ∨ i = ahead k := by rw [detects h,Book.site,Equiv.symm_apply_apply]
  rw [← sum_subset (subset_univ ({k,ahead k} : Finset (Fin n))) (by
    intro a _ t
    simp at t
    simp [p,t]),sum_pair (Ne.symm (Ring.sep h k).2)]
  simp [p]

theorem diagnose (h : 2 ≤ n) (t : Uniform K) (k : Fin n) (a : Legal n) :
    prob k K = 4 * K a (shift.symm a) := by
  have step (i : Legal n) :
      (∑ j, if mismatch k i j then K i j else 0) =
      if mismatch k i (shift.symm i) then K a (shift.symm a) else 0 := by
    rw [sum_eq_single (shift.symm i)]
    · rw [(constant h t i a).2]
    · intro j _ u
      by_cases e : j = shift i
      · subst j
        exact if_neg (fun w => w rfl)
      · simp [t.1 _ _ e u]
    · simp
  unfold prob
  simp only [step]
  rw [← Equiv.sum_comp coords (fun i =>
    if mismatch k i (shift.symm i) then K a (shift.symm a) else 0),
    Fintype.sum_prod_type,Fintype.sum_bool,four_sites h,four_sites h]
  ring

theorem negative_mass (h : 2 ≤ n) (t : Uniform K) (k : Fin n) :
    ∑ i, K i (shift.symm i) = (n:ℝ) / 2 * prob k K := by
  let a := coords (true,k)
  rw [diagnose h t k a]
  calc
    _ = ∑ _i : Legal n, K a (shift.symm a) :=
      sum_congr rfl fun i _ => (constant h t i a).2
    _ = _ := by simp [Ring.count]; ring

end ClockNetwork.Overlap.Network
