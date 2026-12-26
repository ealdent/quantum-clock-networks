import Formal.ClockOverlapTwoEntries

/-! A resident knows only the frequencies of three neighbouring
flags and both bank marginals. Two of the eight outcomes read the
two ordered weights of one spatial contact, at any chosen site. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

open Resident
open Resident.Ring (Legal bad coords turn back ahead stripe)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n]

def corner (k : Fin n) (a b : Legal n) := (bad a.val k,a.val k,b.val k)

omit [NeZero n] in
theorem separate (h : 2 ≤ n) (a : Legal n) : shift a ≠ shift.symm a :=
  fun t => (Ring.alternatives h _ a.property).2.2 (congrArg Subtype.val t)

theorem identify (z : Bool) (a : Legal n) (k : Fin n) :
    (bad a.val k = true ∧ a.val k = !z) ↔ a = coords (z,k) := by
  obtain ⟨⟨b,i⟩,rfl⟩ := coords.surjective a
  rw [Book.localize,Book.site,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  change (k = i ∧ stripe b i.val k = !z) ↔ (b,i) = (z,k)
  by_cases e : k = i
  · subst k
    cases z <;> cases b <;> simp [stripe]
  · simp [e,Ne.symm e]

theorem sees (h : 2 ≤ n) (z : Bool) (a b : Legal n) (k : Fin n) (t : b = shift a ∨ b = shift.symm a) :
    corner k a b = (true,!z,z) ↔ a = coords (z,k) ∧ b = shift a := by
  rw [← identify]
  have p : (shift a).val k = if bad a.val k then !a.val k else a.val k :=
    Ring.turn_local a.val k
  rcases t with rfl|rfl
  · simp only [corner,Prod.mk.injEq,p,and_true]
    cases z <;> cases bad a.val k <;> cases a.val k <;> simp
  · have ne := Ne.symm (separate h a)
    by_cases m : bad a.val k = true
    · have q : bad a.val (ahead k) = false := by
        simpa using (Book.localize a (ahead k)).not.mpr
          (by rw [← (Book.localize a k).mp m]; exact (Ring.sep h k).2)
      have e : (shift.symm a).val k = a.val k := by
        change turn.symm a.val k = _
        rw [Ring.back_local,if_neg (by simp [q])]
      simp only [corner,Prod.mk.injEq,e]
      cases z <;> cases a.val k <;> simp [ne]
    · simp [corner,m]

theorem exchanged (h : 2 ≤ n) (z : Bool) (a b : Legal n) (k : Fin n)
    (t : b = shift a ∨ b = shift.symm a) :
    corner k a b = (false,z,!z) ↔ corner k b a = (true,!z,z) := by
  by_cases e : a.val k = b.val k
  · simp only [corner,Prod.mk.injEq,e]
    cases z <;> cases b.val k <;> simp
  have u : ∀ x : Legal n, x.val k ≠ (shift x).val k →
      x.val (back k) = (shift x).val (back k) := by
    intro x
    rw [Book.in_place h]
    by_cases d : k = Book.site x
    · simp [StillGround.flip,← d,(Ring.sep h k).1]
    · simp [StillGround.flip,d]
  have eq : a.val (back k) = b.val (back k) := by
    rcases t with rfl|t
    · exact u a e
    · have r : a = shift b := (shift.apply_eq_iff_eq_symm_apply.mpr t).symm
      rw [r] at e ⊢
      exact (u _ (Ne.symm e)).symm
  simp only [corner,Prod.mk.injEq,bad,eq]
  cases z <;> cases a.val k <;> cases b.val k <;> cases b.val (back k) <;>
    by_cases d : k.val = 0 <;> simp [d]

def event {X : Type} (r : V → V → X) (K : Table V) (x : X) :=
  ∑ i, ∑ j, if r i j = x then K i j else 0

theorem read_entry {X : Type} {r : V → V → X} {x : X} {K : Table V} {a b : V}
    {e : V ≃ V} (s : OnCycle e K) (p : b = e a ∨ b = e.symm a)
    (u : ∀ i j, j = e i ∨ j = e.symm i → (r i j = x ↔ i = a ∧ j = b)) :
    event r K x = K a b := by
  have only (i j : V) (z : ¬(i = a ∧ j = b)) : (if r i j = x then K i j else 0) = 0 := by
    by_cases t : j = e i ∨ j = e.symm i
    · exact if_neg (mt (u _ _ t).mp z)
    simp [s i j (not_or.mp t).1 (not_or.mp t).2]
  rw [event,sum_eq_single a]
  · rw [sum_eq_single b,if_pos ((u _ _ p).mpr ⟨rfl,rfl⟩)]
    · exact fun j _ h => only _ _ (fun k => h k.2)
    · simp
  · exact fun i _ h => sum_eq_zero fun j _ => only _ _ (fun k => h k.1)
  · simp

end ClockNetwork.Overlap.Network
