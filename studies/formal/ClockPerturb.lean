import Formal.ClockRecords

/-!
Compare two settings on exactly the same receipt pattern. For an
arbitrary background of other inputs a single change toggles every
descendant and only descendants. Earlier complete memories stay fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Reuse Relation

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

variable {p q : V → Bool} {t i j k : V} {x y : Word G Bool}

structure FlipAt (i : V) (p q : V → Bool) : Prop where
  here : p i ≠ q i
  there : ∀ j, j ≠ i → p j = q j

def toggle (p : V → Bool) (i : V) := Function.update p i (!p i)

theorem changed (p : V → Bool) (i : V) : FlipAt i p (toggle p i) := by
  exact ⟨by simp [toggle],fun _ h => (Function.update_of_ne h ..).symm⟩

omit [DecidableEq V] in
theorem rank_path {r : V → ℕ} (e : ∀ i j, sees x i j → r j < r i)
    (h : ReflTransGen (arrows x) i j) : r i ≤ r j := by
  induction h with
  | refl => exact le_rfl
  | tail _ a ih => exact (lt_of_le_of_lt ih (e _ _ a)).le

theorem past (v : Valid (run (parity G) p) t x) (w : Valid (run (parity G) q) t y)
    (s : Same x y) (order : Ranked x) (d : FlipAt i p q)
    (h : ¬ReflTransGen (arrows x) i j) : x j = y j := by
  obtain ⟨r,e⟩ := order
  induction j using (measure r).wf.induction with
  | h j ih =>
    have ne : j ≠ i := by rintro rfl; exact h .refl
    apply reproduce v.honest w.honest s
    · rw [run,run,d.there _ ne]
    intro k a
    exact ih k (e _ _ a) (fun g => h (g.tail a))

theorem downstream (v : Valid (run (parity G) p) t x) (w : Valid (run (parity G) q) t y)
    (s : Same x y) (order : Ranked x) (d : FlipAt i p q)
    (h : ReflTransGen (arrows x) i j) (on : x i ≠ none) : bit x j ≠ bit y j := by
  have first : bit x i ≠ bit y i := by
    rw [output v on,output w ((s.1 _).mp on)]
    have g : heard x i = heard y i := by
      have a (k) : slot x i k = slot y i k := by
        by_cases m : sees x i k
        · have no : ¬ReflTransGen (arrows x) i k := by
            obtain ⟨r,u⟩ := order
            exact (u i k m).not_ge ∘ rank_path u
          rw [v.honest.contents _ _ m,w.honest.contents _ _ ((s.2 _ _).mp m),
            sent,sent,past v w s order d no]
        exact (not_not.mp m).trans (not_not.mp (mt (s.2 _ _).mpr m)).symm
      simp only [heard,a]
    rw [g,Ne,Bool.xor_left_inj]; exact d.here
  obtain ⟨r,e⟩ := order
  induction h with
  | refl => exact first
  | @tail k j m a ih =>
    have z : j ≠ i := by
      rintro rfl; exact (e _ _ a).not_ge (rank_path e m)
    rw [previous v a,previous w ((s.2 _ _).mp a),d.there j z,Ne,Bool.xor_right_inj]
    exact ih

omit [DecidableEq V] in
theorem path_tail (g : ReflTransGen (arrows x) i k) (m : arrows x k j) :
    TransGen (arrows x) i j := by
  induction g generalizing j with
  | refl => exact .single m
  | tail _ h ih => exact (ih h).tail m

theorem effect (v : Valid (run (parity G) p) t x) (w : Valid (run (parity G) q) t y)
    (s : Same x y) (order : Ranked x) (d : FlipAt i p q) (a : i ≠ j) :
    bit x j ≠ bit y j ↔ TransGen (arrows x) i j := by
  constructor
  · intro h
    have k : ReflTransGen (arrows x) i j := by
      by_contra n
      apply h; rw [bit,bit,sent,sent,past v w s order d n]
    induction k with
    | refl => exact (a rfl).elim
    | @tail k j g m _ => exact path_tail g m
  intro k
  obtain ⟨l,b,_⟩ := k.to_reflTransGen.cases_head.resolve_left a
  exact downstream v w s order d k.to_reflTransGen (v.honest.cites b)

end ClockNetwork.Records
