import Formal.ClockOverlapSamples
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The seven test patterns come from physical rings of sizes two to
four, including patterns with three failed bonds. Each pattern is
a separate possibility. They need never be presented in a sequence. -/
namespace ClockNetwork.Overlap.Wire
open Resident.Ring (Mask back bad)
variable {X : Type}

abbrev Table (X : Type) := Bool → Bool → Bool → Rel X

/-- Arguments of E are the common displayed bit, local bond failure,
source bit, and the two unobserved symbols at that bond. -/
def Admits (E : Table X) (b : Bool) {n : ℕ} (a q : Mask n) :=
  ∃ r : Fin n → X, ∀ i, E b (bad a i) (q i) (r (back i)) (r i)

def Small (E : Table X) (b : Bool) :=
  ∀ {n : ℕ}, 2 ≤ n → n ≤ 4 → ∀ a q : Mask n, Admits E b a q ↔ loop q = sign b

private theorem pair (E : Table X) (b : Bool) (a q : Mask 2) :
    Admits E b a q ↔ two (E b (bad a 0) (q 0)) (E b (bad a 1) (q 1)) := by
  constructor
  · rintro ⟨r,k⟩
    exact ⟨r 1,r 0,k 0,k 1⟩
  · rintro ⟨x,y,g,h⟩
    refine ⟨![y,x],fun i => ?_⟩
    fin_cases i <;> first | exact g | exact h

private theorem triple (E : Table X) (b : Bool) (a q : Mask 3) :
    Admits E b a q ↔ three (E b (bad a 0) (q 0)) (E b (bad a 1) (q 1))
      (E b (bad a 2) (q 2)) := by
  constructor
  · rintro ⟨r,k⟩
    exact ⟨r 2,r 0,r 1,k 0,k 1,k 2⟩
  · rintro ⟨x,y,z,g,h,t⟩
    refine ⟨![y,z,x],fun i => ?_⟩
    fin_cases i <;> first | exact g | exact h | exact t

private theorem ring_four (E : Table X) (b : Bool) (a q : Mask 4) :
    Admits E b a q ↔ four (E b (bad a 0) (q 0)) (E b (bad a 1) (q 1))
      (E b (bad a 2) (q 2)) (E b (bad a 3) (q 3)) := by
  constructor
  · rintro ⟨r,k⟩
    exact ⟨r 3,r 0,r 1,r 2,k 0,k 1,k 2,k 3⟩
  · rintro ⟨x,y,z,w,g,h,t,u⟩
    refine ⟨![y,z,w,x],fun i => ?_⟩
    fin_cases i <;> first | exact g | exact h | exact t | exact u

private theorem p3 (a b c : Bool) :
    loop ![a,b,c] = sign a * sign b * sign c := by rw [loop,Fin.prod_univ_three]; rfl

private theorem p4 (a b c d : Bool) :
    loop ![a,b,c,d] = sign a * sign b * sign c * sign d := by rw [loop,Fin.prod_univ_four]; rfl

theorem rings {E : Table X} {b : Bool} (k : Small E b) :
    Samples (E b false false) (E b false true) (E b true b) (E b true (!b)) := by
  have p (a q : Mask 2) := (pair E b a q).symm.trans (k (by decide) (by decide) _ _)
  have t (a q : Mask 3) := (triple E b a q).symm.trans (k (by decide) (by decide) _ _)
  have s (a q : Mask 4) := (ring_four E b a q).symm.trans (k (by decide) (by decide) _ _)
  constructor
  · exact mt (p ![false,true] ![true,b]).mp (by
      cases b <;> norm_num [loop,Fin.prod_univ_two])
  · exact (t ![false,false,true] ![true,true,b]).mpr (by
      cases b <;> norm_num [p3])
  · exact mt (t ![false,false,false] ![!b,true,true]).mp (by
      cases b <;> norm_num [p3])
  · exact (t ![false,true,false] ![!b,!b,b]).mpr (by
      cases b <;> norm_num [p3])
  · exact mt (p ![false,true] ![false,!b]).mp (by
      cases b <;> norm_num [loop,Fin.prod_univ_two])
  · exact (s ![false,false,false,true] ![false,true,false,!b]).mpr (by
      cases b <;> norm_num [p4])
  · exact (s ![false,false,true,false] ![b,true,b,!b]).mpr (by
      cases b <;> norm_num [p4])

end ClockNetwork.Overlap.Wire
