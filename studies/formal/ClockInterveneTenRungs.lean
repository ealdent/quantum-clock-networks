import Formal.ClockInterveneBandsFour

/-! Why three labels apiece can fail. No computer search is needed
for the lemma below. In a row of ten addresses the two trit colorings
must admit a like-colored pair whose sums are six apart. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

namespace Rungs
abbrev Label := Fin 10 → Fin 3

def Far (f : Label) (k : ℕ) := ∀ a b : Fin 10, b.val = a.val + k → f a ≠ f b
def Hit (f g : Label) :=
  ∃ a b c d : Fin 10, a.val+b.val = c.val+d.val+6 ∧ f a = f c ∧ g b = g d

theorem avoid {f g : Label} (n : ¬ Hit f g) {i j : ℕ}
    (h : i+j = 6 ∨ i = 6+j ∨ j = 6+i) : Far f i ∨ Far g j := by
  by_contra b
  unfold Far at b
  push_neg at b
  obtain ⟨⟨x,y,a,e⟩,u,v,c,k⟩ := b
  rcases h with h|h|h
  · exact n ⟨y,v,x,u,by omega,e.symm,k.symm⟩
  · exact n ⟨y,u,x,v,by omega,e.symm,k⟩
  exact n ⟨x,v,y,u,by omega,e,k.symm⟩

theorem last_color : ∀ {a b c d : Fin 3}, a ≠ b → a ≠ c → b ≠ c →
    a ≠ d → b ≠ d → c = d := by decide +kernel

theorem zero (f : Label) : ¬ Far f 0 := fun e => e 0 0 rfl rfl

theorem nine {f : Label} (t : Far f 3) (s : Far f 6) : ¬ Far f 9 := by
  intro n
  apply n 0 9 rfl
  exact last_color (t 3 6 rfl) (t 0 3 rfl).symm (s 0 6 rfl).symm (s 3 9 rfl) (t 6 9 rfl)

theorem half {f g : Label} (n : ¬ Hit f g) :
    (Far f 3 ∧ Far g 3) ∧ (Far f 6 ∧ Far g 6) := by
  have a := (avoid n (i := 6) (j := 0) (by decide)).resolve_right (zero g)
  have b := (avoid n (i := 0) (j := 6) (by decide)).resolve_left (zero f)
  refine ⟨?_,a,b⟩
  rcases avoid n (i := 3) (j := 3) (by decide) with h|h
  · exact ⟨h,(avoid n (i := 9) (by decide)).resolve_left (nine h a)⟩
  exact ⟨(avoid n (j := 9) (by decide)).resolve_right (nine h b),h⟩

theorem both_gaps {f : Label} (s : Far f 6) (a : Far f 2) (b : Far f 4) : False :=
  s 0 6 rfl (last_color (a 2 4 rfl) (a 0 2 rfl).symm (b 0 4 rfl).symm
    (b 2 6 rfl) (a 4 6 rfl))

theorem two_away {f : Label} (s : Far f 6) (t : Far f 3) (b : Far f 2) :
    ¬ Far f 1 ∧ ¬ Far f 5 := by
  constructor
  · intro u
    exact t 0 3 rfl (last_color (u 1 2 rfl) (u 0 1 rfl).symm (b 0 2 rfl).symm
      (b 1 3 rfl) (u 2 3 rfl))
  intro v
  have x : f 0 = f 1 := last_color (t 3 6 rfl) (t 0 3 rfl).symm (s 0 6 rfl).symm
    (b 1 3 rfl).symm (v 1 6 rfl).symm
  have y : f 1 = f 2 := last_color (t 4 7 rfl) (t 1 4 rfl).symm (s 1 7 rfl).symm
    (b 2 4 rfl).symm (v 2 7 rfl).symm
  exact b 0 2 rfl (x.trans y)

theorem four_away {f : Label} (s : Far f 6) (t : Far f 3) (b : Far f 4) :
    ¬ Far f 1 ∧ ¬ Far f 7 := by
  constructor
  · intro u
    have x : f 0 = f 2 := last_color (t 3 6 rfl) (t 0 3 rfl).symm (s 0 6 rfl).symm
      (u 2 3 rfl).symm (b 2 6 rfl).symm
    have y : f 2 = f 4 := last_color (t 5 8 rfl) (t 2 5 rfl).symm (s 2 8 rfl).symm
      (u 4 5 rfl).symm (b 4 8 rfl).symm
    exact b 0 4 rfl (x.trans y)
  intro v
  have x : f 3 = f 4 := last_color (v 0 7 rfl) (t 0 3 rfl) (b 3 7 rfl).symm
    (b 0 4 rfl) (t 4 7 rfl).symm
  have y : f 4 = f 5 := last_color (v 1 8 rfl) (t 1 4 rfl) (b 4 8 rfl).symm
    (b 1 5 rfl) (t 5 8 rfl).symm
  have z : f 5 = f 6 := last_color (v 2 9 rfl) (t 2 5 rfl) (b 5 9 rfl).symm
    (b 2 6 rfl) (t 6 9 rfl).symm
  exact t 3 6 rfl (x.trans (y.trans z))

theorem trits (f g : Label) : Hit f g := by
  by_contra n
  obtain ⟨⟨u,v⟩,a,b⟩ := half n
  have p := avoid n (i := 2) (j := 4) (by decide)
  have q := avoid n (i := 4) (j := 2) (by decide)
  rcases p with p|p <;> rcases q with q|q
  · exact both_gaps a p q
  · exact (two_away b v q).2 ((avoid n (i := 1) (by decide)).resolve_left (two_away a u p).1)
  · exact (four_away b v p).2 ((avoid n (i := 1) (by decide)).resolve_left (four_away a u q).1)
  exact both_gaps b q p
end Rungs

end ClockNetwork.Intervene.Carrier
