import Formal.RingRouting

/-!
A bijection on all Bell assignments, including parallel pairs.
Every internal string lives at exactly one group. The other groups
have a singleton alphabet of private strings.
-/
noncomputable section
namespace RingDivide
open RingStation RingGraph RingWiring RingLocal RingTensor RingGrid RingRouting
open RingBundle RingRows RingSignal RingCode RingPort

variable {E L : Type} [DecidableEq L] {R : RingHaar.Ring E} {X : Links E L}

abbrev RestOne (l : L) (p : Active .single) := {k : L // k ≠ l ∧ p.val = .endC} → Bit
abbrev RestTwo (a b : L) (p : Active .double) :=
  {k : L // k ≠ a ∧ k ≠ b ∧ p.val = .hubB} → Bit
def centerOne : Active .single := ⟨.endC,by decide⟩
def centerTwo : Active .double := ⟨.hubB,by decide⟩

def divideOne (l : L) : Aux L ≃ Index .single × (∀ p, RestOne l p) where
  toFun f := (f l,fun _ k => f k.val)
  invFun x k := if h : k = l then (x.1 : Bit) else x.2 centerOne ⟨k,h,rfl⟩
  left_inv f := by
    funext k
    by_cases h : k = l <;> simp [h]
  right_inv x := by
    apply Prod.ext
    · simp
    · funext p k
      have d : p = centerOne := Subtype.ext k.property.2
      subst p
      simp only [dif_neg k.property.1]

def divideTwo (a b : L) (ne : a ≠ b) : Aux L ≃ Index .double × (∀ p, RestTwo a b p) where
  toFun f := ((f a,f b),fun _ k => f k.val)
  invFun x k := if h : k = a then (x.1 : Legs).1 else
    if q : k = b then (x.1 : Legs).2 else x.2 centerTwo ⟨k,h,q,rfl⟩
  left_inv f := by
    funext k
    by_cases h : k = a
    · simp [h]
    · by_cases q : k = b <;> simp [h,q,ne.symm]
  right_inv x := by
    apply Prod.ext
    · simp [ne.symm]
    · funext p k
      have d : p = centerTwo := Subtype.ext k.property.2.2
      subst p
      simp only [dif_neg k.property.1,dif_neg k.property.2.1]

theorem one_assist (a : One R X) (p : Active .single) (f h : Aux L) :
    See p.val (assist X a.lab) f h ↔
    visible p.val .endA .endC (f a.link) (h a.link) ∧
    (divideOne a.link f).2 p = (divideOne a.link h).2 p := by
  constructor
  · intro v
    refine ⟨(reversed a.bell).mp (v a.link),?_⟩
    funext k
    apply v
    rw [a.extra _ k.property.1]
    exact Or.inl k.property.2.symm
  · rintro ⟨v,d⟩ k
    by_cases eq : k = a.link
    · subst k
      exact (reversed a.bell).mpr v
    · rw [a.extra k eq]
      rintro (w|w) <;> exact congrFun d ⟨k,eq,w.symm⟩

theorem two_assist (a : Two R X) (p : Active .double) (f h : Aux L) :
    See p.val (assist X a.lab) f h ↔
    (visible p.val .endA .hubB (f a.left) (h a.left) ∧
     visible p.val .endC .hubB (f a.right) (h a.right)) ∧
    (divideTwo a.left a.right a.ne f).2 p = (divideTwo a.left a.right a.ne h).2 p := by
  constructor
  · intro v
    refine ⟨⟨(reversed a.bellA).mp (v a.left),(reversed a.bellC).mp (v a.right)⟩,?_⟩
    funext k
    apply v
    rw [a.extra _ k.property.1 k.property.2.1]
    exact Or.inl k.property.2.2.symm
  · rintro ⟨⟨v,w⟩,d⟩ k
    by_cases eq : k = a.left
    · subst k
      exact (reversed a.bellA).mpr v
    by_cases ne : k = a.right
    · subst k
      exact (reversed a.bellC).mpr w
    rw [a.extra k eq ne]
    rintro (q|q) <;> exact congrFun d ⟨k,eq,ne,q.symm⟩

end RingDivide
