import Formal.ClockReaderDirection

/-!
A detector at site zero can change only on an incident slide.
Each slide relation is a partial matching even in sectors with
several walls and inconsistent clock records.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Wall
def incident (i : ZMod n) (x y : Basis n q) :=
  x.2 = y.2 ∧ (Slide i x.1 y.1 ∨ Slide i y.1 x.1) ∧ x.2 i = none ∧ x.2 (i+1) = none

def changes (x y : Basis n q) :=
  Bond (rule n) x y ∧ ¬ (broken x.1 0 ↔ broken y.1 0)

variable {i : ZMod n} {a b c : Paint n q} {x y z : Basis n q}

omit [NeZero q] [NeZero n] in
theorem ahead (p : Slide i a b) (r : Slide i a c) : b = c := by
  funext j
  by_cases h : j = i+1
  · subst j
    rw [not_not.mp p.gone,not_not.mp r.gone,← p.keep i (next_ne i),← r.keep i (next_ne i)]
  rw [← p.keep j h,← r.keep j h]

omit [NeZero q] [NeZero n] in
theorem behind (p : Slide i b a) (r : Slide i c a) : b = c := by
  funext j
  by_cases h : j = i+1
  · subst j
    apply add_right_cancel (b:=(1:ZMod q))
    rw [← not_not.mp p.next,← not_not.mp r.next,p.keep _ (next_ne _).symm,
      r.keep _ (next_ne _).symm]
  rw [p.keep j h,r.keep j h]

omit [NeZero q] in
theorem one_partner (p : incident i x y) (r : incident i x z) : y = z := by
  refine Prod.ext ?_ (p.1.symm.trans r.1)
  rcases p.2.1 with k|k <;> rcases r.2.1 with m|m
  · exact ahead k m
  · exact (m.gone k.old).elim
  · exact (k.gone m.old).elim
  exact behind k m

omit [NeZero q] in
theorem incident_iff : changes x y ↔ incident 0 x y ∨ incident (-1) x y := by
  constructor
  · rintro ⟨(⟨s,_⟩|⟨g,i,h,p,d⟩),k⟩
    · exact (k (by rw [s])).elim
    by_cases a : i = 0
    · subst i; exact Or.inl ⟨g,h,p,d⟩
    by_cases b : i = -1
    · subst i; exact Or.inr ⟨g,h,p,d⟩
    have f : 0 ≠ i+1 := fun v => b (eq_neg_of_add_eq_zero_left v.symm)
    exact (k (h.elim (fun m => m.elsewhere (Ne.symm a) f)
      (fun m => (m.elsewhere (Ne.symm a) f).symm))).elim
  rintro (⟨g,h,p,d⟩|⟨g,h,p,d⟩)
  · refine ⟨Or.inr ⟨g,0,h,p,d⟩,fun k => ?_⟩
    exact h.elim (fun m => m.gone (k.mp m.old)) (fun m => m.gone (k.mpr m.old))
  refine ⟨Or.inr ⟨g,-1,h,p,d⟩,fun k => ?_⟩
  rw [← neg_add_cancel (1:ZMod n)] at k
  exact h.elim (fun m => m.next (k.mpr m.new)) (fun m => m.next (k.mp m.new))

theorem few (x : Basis n q) : (univ.filter (changes x)).card ≤ 2 := by
  have h (j) : (univ.filter (incident j x)).card ≤ 1 := by
    exact card_le_one.mpr (fun _ a _ b => one_partner (mem_filter.mp a).2 (mem_filter.mp b).2)
  have p : univ.filter (changes x) =
      (univ.filter (incident 0 x)) ∪ (univ.filter (incident (-1) x)) := by
    ext y; simp [incident_iff]
  rw [p]
  exact (card_union_le ..).trans (Nat.add_le_add (h _) (h _))

end ClockNetwork.Resonance
