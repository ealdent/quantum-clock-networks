import Formal.ClockOverlapRings

/-! Necessary and sufficient local rule. An exact small-ring test
guarantees the answer at arbitrary size, for this architecture only. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open Resident.Ring (Mask)
variable {X : Type}

theorem needs_symbol {E : Table X} {b : Bool} (k : Small E b) : Nontrivial X :=
  at_least_two (rings k)

/-- Without a local distinction between ordinary and crossed bonds,
doubling a ring preserves admissibility but can reverse the answer.
There is no limit on the hidden alphabet X. -/
theorem need_defect {E : Table X} (k : Small E true)
    (blind : ∀ d q, E true d q = E true false q) : False := by
  have ok := (k (n := 2) (by decide) (by decide) ![false,false] ![true,false]).mpr
    (by norm_num [loop,Fin.prod_univ_two])
  obtain ⟨r,h⟩ := ok
  have p := h 0
  have t := h 1
  rw [blind] at p t
  have z := (k (n := 4) (by decide) (by decide) ![false,false,false,false]
    ![true,false,true,false]).mp (by
      refine ⟨![r 0,r 1,r 0,r 1],fun i => ?_⟩
      rw [blind]
      fin_cases i <;> first | exact p | exact t)
  rw [loop,Fin.prod_univ_four] at z
  change sign true * sign false * sign true * sign false = sign true at z
  norm_num at z

def rule : Table Bool := fun b d q x y => x = (y ^^ localBit b d q)

theorem necessary {E : Table Bool} {b : Bool} (k : Small E b) : E b = rule b := by
  obtain ⟨a,g,c,f⟩ := forced_table (rings k)
  funext d q x y
  apply propext
  have ne : (x ≠ y) ↔ x = !y := by cases x <;> cases y <;> decide
  specialize a x y
  specialize g x y
  specialize c x y
  specialize f x y
  rw [ne] at g f
  cases b <;> cases d <;> cases q <;> simp [rule,localBit] <;> first
    | exact a
    | exact c
    | exact g
    | exact f

theorem sufficient {n : ℕ} [NeZero n] (a q : Mask n) (b : Bool) :
    Admits rule b a q ↔ loop q = sign b := by
  have t : Admits rule b a q ↔ loop (corrected a q b) = 1 := by
    constructor
    · rintro ⟨r,h⟩
      exact forced (e := ring n) (g := r) h
    · intro h
      obtain ⟨r,⟨_,k⟩,_⟩ := (aligned connected _ 0 false).mp h
      exact ⟨r,k⟩
  rw [t,check]
  constructor
  · intro h
    calc
      _ = loop q * (sign b * sign b) := by simp
      _ = sign b := by rw [← mul_assoc,h,one_mul]
  · intro h
    rw [h,sign_pair]

theorem all_sizes (E : Table Bool) (b : Bool) :
    Small E b ↔ ∀ {n : ℕ}, 2 ≤ n → ∀ a q : Mask n, Admits E b a q ↔ loop q = sign b := by
  constructor
  · intro t n h a q
    letI : NeZero n := ⟨by omega⟩
    rw [Admits,necessary t]
    exact sufficient a q b
  · exact fun k _ h _ => k h

theorem unique (E : Table Bool) : (∀ b, Small E b) ↔ E = rule := by
  constructor
  · exact fun h => funext fun b => necessary (h b)
  · rintro rfl b n h _ a q
    letI : NeZero n := ⟨by omega⟩
    exact sufficient a q b

end ClockNetwork.Overlap.Wire
