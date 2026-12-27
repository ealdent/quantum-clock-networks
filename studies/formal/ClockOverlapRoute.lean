import Formal.ClockOverlapOptimum

/-! A bypass takes a yes contact and returns by a no contact.
Only entries with room in the required direction can be used. This
is connectivity of possible reports. The intermediate vertices and
the path length are not measurements by an observer. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

def arc (x y : V) : Table V := fun i j =>
  (if i = x ∧ j = y then 1 else 0) - (if i = y ∧ j = x then 1 else 0)

variable {o x y : V} {yes : V → Prop} {c J : Table V}

omit [Fintype V] in
theorem arc_ok (e : J x y < c x y) : Tangent c J (arc x y) := by
  constructor
  · intro i j
    simp [arc,and_comm]
  · intro i j h
    by_cases u : i = x ∧ j = y
    · rw [u.1,u.2]
      exact e
    simp only [arc,if_neg u] at h
    split at h <;> linarith

theorem arc_row (x y i : V) :
    row (arc x y) i = (if i = x then 1 else 0) - (if i = y then 1 else 0) := by
  simp [row,arc,sum_sub_distrib,ite_and]

theorem arc_score (x y o : V) (yes : V → Prop) :
    score o yes (arc x y) =
      (if o = x ∧ yes y then 1 else 0) - (if o = y ∧ yes x then 1 else 0) := by
  have a (i j : V) : (∑ v, if yes v then (if o = i ∧ v = j then (1:ℝ) else 0) else 0) =
      (if o = i ∧ yes j then 1 else 0) := by
    rw [sum_eq_single j]
    · by_cases b : yes j <;> simp [b]
    · intro v _ k
      simp [k]
    · simp
  unfold score arc
  simp only [show ∀ (p : Prop) [Decidable p] (a b : ℝ),
      (if p then a-b else 0) = (if p then a else 0) - (if p then b else 0)
    from fun _ _ _ _ => by split <;> simp]
  rw [sum_sub_distrib,a,a]

inductive Reach (c J : Table V) (o : V) (yes : V → Prop) : V → Prop
  | first {v} : v ≠ o → yes v → J o v < c o v → Reach c J o yes v
  | next {u v} : Reach c J o yes u → v ≠ o → J u v < c u v → Reach c J o yes v

def Bypass (c J : Table V) (o : V) (yes : V → Prop) :=
  ∃ v, Reach c J o yes v ∧ ¬yes v ∧ J v o < c v o

theorem direction (s : Reach c J o yes x) :
    x ≠ o ∧ ∃ D, Tangent c J D ∧ score o yes D = 1 ∧
      ∀ i, row D i = (if i = o then 1 else 0) - (if i = x then 1 else 0) := by
  induction s with
  | @first v u t e =>
    exact ⟨u,_,arc_ok e,by simp [arc_score,Ne.symm u,t],arc_row _ _⟩
  | @next u v _ t e ih =>
    obtain ⟨k,D,d,a,b⟩ := ih
    refine ⟨t,_,combine d (arc_ok e),?_,fun i => ?_⟩
    · simp [score_add,a,arc_score,Ne.symm k,Ne.symm t]
    · simp only [row,Pi.add_apply,sum_add_distrib]
      change row D i + row (arc u v) i = _
      rw [b,arc_row]
      ring

theorem bypass_gain (f : Free c J) (t : Bypass c J o yes) :
    ∃ K, Free c K ∧ score o yes J < score o yes K := by
  obtain ⟨x,s,a,e⟩ := t
  obtain ⟨k,D,d,u,b⟩ := direction s
  apply improve f (combine d (arc_ok e))
  · intro i
    simp only [row,Pi.add_apply,sum_add_distrib]
    change row D i + row (arc x o) i = 0
    rw [b,arc_row]
    ring
  · simp [score_add,u,arc_score,Ne.symm k,a]

end ClockNetwork.Overlap.Network
