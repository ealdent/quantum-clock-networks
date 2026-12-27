import Formal.ClockYield

/-!
If the independent settings are hidden too, the sent values cannot
distinguish any two possible origins on the same active interval.
There is an explicit weight-preserving permutation of inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Reuse Relation Circle

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

variable [Fintype V] (a : Track G)

def exchange (a : Track G) (z r : Pattern G) := (coding a z).trans (coding a r).symm

theorem exchange_sent {z r : Pattern G} (e : active z.val.2 = active r.val.2) (p : V → Bool) :
    sent (history a r (exchange a z r p)) = sent (history a z p) := by
  have k : coding a r (exchange a z r p) = coding a z p := Equiv.apply_symm_apply ..
  funext i
  have h : z.val.2 i ≠ none ↔ r.val.2 i ≠ none := by rw [← mem_active,e,mem_active]
  have b := not_iff_not.mp ((shape a z p).1 i)
  have c := not_iff_not.mp ((shape a r (exchange a z r p)).1 i)
  by_cases on : z.val.2 i ≠ none
  · have u := congrFun k i
    change full a r _ i = full a z p i at u
    simp only [full,if_neg on,if_neg (h.mp on),bit] at u
    have l := ((shape a r (exchange a z r p)).1 i).mpr (h.mp on)
    have g := ((shape a z p).1 i).mpr on
    obtain ⟨_,x⟩ := Option.ne_none_iff_exists'.mp (mt (sent_none ..).mp l)
    obtain ⟨_,y⟩ := Option.ne_none_iff_exists'.mp (mt (sent_none ..).mp g)
    rw [x,y,Option.some.injEq]
    rw [x,y] at u; exact u
  rw [(sent_none ..).mpr (c.mpr (not_not.mp (mt h.mpr on))),
    (sent_none ..).mpr (b.mpr (not_not.mp on))]

theorem output_law {z r : Pattern G} (e : active z.val.2 = active r.val.2)
    (test : (V → Option Bool) → ℝ) :
    (∑ p, Complex.normSq (init (fair _) p) * test (sent (history a z p))) =
      ∑ p, Complex.normSq (init (fair _) p) * test (sent (history a r p)) := by
  apply Fintype.sum_equiv (exchange a z r)
  intro p
  rw [exchange_sent a e,equal_weight p (exchange a z r p)]

omit [Fintype V] in
theorem zero_move {x : Word G Bool} {t : V} (v : Valid (run (parity G) (fun _ => false)) t x)
    (h : Ranked x) (i : V) (active_i : x i ≠ none) :
    ∃ y, Valid (run (parity G) (fun _ => false)) i y ∧ sent y = sent x := by
  obtain ⟨r,b⟩ := h
  induction i using (measure r).wf.induction with
  | h i ih =>
    by_cases d : i = t
    · subst i; exact ⟨_,v,rfl⟩
    obtain ⟨j,s,_⟩ := v.parent d active_i
    obtain ⟨y,w,k⟩ := ih j (b _ _ s) (v.honest.cites s)
    have m (l : V) : y l ≠ none ↔ x l ≠ none :=
      not_congr (by rw [← sent_none,k,sent_none])
    have g := (w.honest.pair i j (sees_adj s) ((m i).mpr active_i)
      ((m j).mpr (v.honest.cites s))).mpr (fun z => z (w.empty _))
    exact ⟨_,alternative w g rfl rfl,(identical w g rfl rfl).trans k⟩

include a

theorem any_origin (z : Pattern G) {i : V} (k : i ∈ active z.val.2) :
    ∃ r : Pattern G, r.val.1 = i ∧ active r.val.2 = active z.val.2 := by
  let p : V → Bool := fun _ => false
  have h := ((shape a z p).1 i).mpr (mem_active.mp k)
  obtain ⟨y,v,m⟩ := zero_move (legal a z p) (ordered a z p) i h
  let g : Good (run (parity G) p) := ⟨(i,y),v⟩
  refine ⟨skeleton a _ g,rfl,?_⟩
  ext j
  rw [mem_active,mem_active]
  change (picture a _ g).val j ≠ none ↔ _
  rw [← (picture_same a _ g).1 j,← (shape a z p).1 j]
  change y j ≠ none ↔ _
  exact not_congr (by rw [← sent_none,m,sent_none])

theorem reversed {z : Pattern G} {i j : V} (s : sees z.val.2 j i) :
    ∃ r : Pattern G, active z.val.2 = active r.val.2 ∧ sees r.val.2 i j := by
  obtain ⟨r,e,k⟩ := any_origin a z (mem_active.mpr (sees_active s))
  have g (l : V) (b : z.val.2 l ≠ none) : r.val.2 l ≠ none :=
    mem_active.mp (k ▸ mem_active.mpr b)
  exact ⟨r,k.symm,(r.property.honest.pair i j (sees_adj s).symm (g i (z.property.honest.cites s))
    (g j (sees_active s))).mpr (fun f => f (e ▸ r.property.empty _))⟩

end ClockNetwork.Records
