import Formal.ClockOverlapFailure
import Formal.ClockOverlapGain

/-! Compose the observable comparison with the occupation test at
lamp three. On this one reading A really has an answer absent from
B. The exact two-bank state, law and configuration nevertheless
do not identify an earlier occupation by this resident. -/
noncomputable section
namespace ClockNetwork.Overlap.Network.Six
open Finset Classical Resident
open Pair (Row)
open Resident.Ring (Legal Mask coords turn ahead back)
open Resident.Ring.Panel (shift)
open RingPair (instrument Admitted neighbour)

open RingPair (page spread oriented)
open Wire (Word Gain)

theorem lamp_three {r : Row 6} (t : Admitted r) :
    Gain r.2.flags r.1.flags r.1.data 2 ↔
      r.1.flags 2 = true ∧ r.2.flags 2 = false :=
  inside (by decide) t r.1.data (i := 2) (by decide) (by decide)

def more (r : Row 6) := Gain r.2.flags r.1.flags r.1.data 2

theorem isolated (x : Word 6) :
    more (spread x 2) ∧ ¬more (spread x 3).swap ∧ ¬more (spread x 1).swap ∧
    (spread x 2).1 = (spread x 3).swap.1 ∧ (spread x 2).2 = (spread x 1).swap.2 := by
  have h : 2 ≤ 6 := by decide
  have a := RingPair.spread_ok h x 2 (by decide)
  have b := (RingPair.other h (RingPair.spread_ok h x 3 (by decide))).1
  have c := (RingPair.other h (RingPair.spread_ok h x 1 (by decide))).1
  simp only [more,lamp_three a,lamp_three b,lamp_three c]
  simp [spread,page,Ring.stripe]

theorem both_needed (x : Word 6) :
    (¬∃ f : Word 6 → Prop, ∀ r, Admitted r → (f r.1 ↔ more r)) ∧
    (¬∃ f : Word 6 → Prop, ∀ r, Admitted r → (f r.2 ↔ more r)) := by
  have h : 2 ≤ 6 := by decide
  have a := RingPair.spread_ok h x 2 (by decide)
  have b := (RingPair.other h (RingPair.spread_ok h x 3 (by decide))).1
  have c := (RingPair.other h (RingPair.spread_ok h x 1 (by decide))).1
  obtain ⟨u,v,w,l,r⟩ := isolated x
  constructor
  · rintro ⟨_,k⟩
    exact v ((k _ b).mp (l ▸ (k _ a).mpr u))
  · rintro ⟨_,k⟩
    exact w ((k _ c).mp (r ▸ (k _ a).mpr u))

theorem seam (x : Word 6) :
    ∃ r s : Row 6, Admitted r ∧ Admitted s ∧
      r.1.flags 0 = s.1.flags 0 ∧ r.2 = s.2 ∧
      Gain r.2.flags r.1.flags x.data 0 ∧ ¬Gain s.2.flags s.1.flags x.data 0 := by
  let a : Legal 6 := coords (false,1)
  let b : Legal 6 := coords (false,2)
  let c : Legal 6 := coords (false,3)
  have h : 2 ≤ 6 := by decide
  have u : Admitted (words x a b) := (physical h _ _ _).mpr (Or.inl
    (Subtype.ext (show (Ring.stripe false 2 : Mask 6) = turn (Ring.stripe false 1) by
      funext i; fin_cases i <;> decide)))
  have v : Admitted (words x c b) := (physical h _ _ _).mpr (Or.inr
    (Subtype.ext (show (Ring.stripe false 2 : Mask 6) = turn.symm (Ring.stripe false 3) by
      funext i; fin_cases i <;> decide)))
  refine ⟨_,_,u,v,rfl,rfl,?_,?_⟩
  · rw [local_gain h u]
    change access (Ring.stripe false 1 : Mask 6) 0 ∧ ¬access (Ring.stripe false 2 : Mask 6) 0
    unfold access
    decide
  · rw [local_gain h v]
    change ¬(access (Ring.stripe false 3 : Mask 6) 0 ∧ ¬access (Ring.stripe false 2 : Mask 6) 0)
    unfold access
    decide

/-- Allow the test the complete flag law in addition to every physical register. -/
theorem distinction {X : Type} (x : Word 6)
    (test : Law (Row 6) (Fin 6 × Bool) → (Row 6 → ℂ) → Table (Legal 6) → Row 6 → X) :
    let r := spread x 2
    let f := oriented (n := 6) false
    let u := f ∘ RingPair.both turn.symm
    let v := f ∘ RingPair.both turn
    (instrument 6).energy f = 0 ∧ f r = 1 ∧ more r ∧
    Pair.LearnedBoth (RingPair.both turn.symm r) r x.data 2 ∧
    ¬Pair.LearnedBoth (RingPair.both turn r) r x.data 2 ∧ ¬Pair.LearnedBoth r r x.data 2 ∧
    test (instrument 6) u (flags u) r = test (instrument 6) v (flags v) r := by
  have t := RingPair.achieved (by decide : 2 ≤ 6) false
  exact ⟨t,RingPair.definite x,(isolated x).1,
    RingPair.no_test x _ t (fun l f => test l f (flags f))⟩

end ClockNetwork.Overlap.Network.Six
