import Formal.ClockCompatible
import Formal.ClockJointGap
import Formal.ClockStability

/-!
All states with one wall, including every possible erroneous record.
Separate the weight outside these fibers before estimating the energy.
The color does not have to be observed or coprime to the system size.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type}

def Single (a : Paint n q) := ∃ t, walls a = {t}

variable (e : (n:ZMod q) ≠ 0)
include e

def insertions (B : Type) (e : (n:ZMod q) ≠ 0) :
    State (graph n) B × ZMod q ↪ Space n q B where
  toFun v := put v.2 v.1
  inj' := by
    rintro ⟨⟨t,x⟩,c⟩ ⟨⟨i,y⟩,d⟩ h
    have k : texture t c = texture i d := congrArg Prod.fst h
    have a : t = i := by
      have m := congrArg walls k
      rw [one _ _ e,one _ _ e,singleton_inj] at m
      exact m
    subst i
    have b := congrFun k t
    rw [color,color] at b
    have a : x = y := congrArg Prod.snd h
    subst y; subst d; rfl

omit [NeZero q] in
theorem in_fiber (a : State (graph n) B) (c : ZMod q) : Single (put c a).1 :=
  ⟨_,one _ _ e⟩

omit [NeZero q] in
theorem image (z : Space n q B) : z ∈ Set.range (insertions B e) ↔ Single z.1 := by
  constructor
  · rintro ⟨⟨a,c⟩,rfl⟩; exact in_fiber e a c
  rintro ⟨t,k⟩
  exact ⟨((t,z.2),z.1 t),Prod.ext (recover z.1 t (fun j h => by
    rw [← mem_walls,k,mem_singleton]; exact h)).symm rfl⟩

omit [NeZero q] in
theorem raised (a : Paint n q) (h : ¬Single a) : 2 ≤ (walls a).card := by
  have lo := card_pos.mpr (unavoidable e a)
  have d : (walls a).card ≠ 1 := mt card_eq_one.mp h
  omega

variable [Fintype B]

theorem sum_one_wall (H : Space n q B → ℝ) :
    (∑ z, if Single z.1 then H z else 0) = ∑ a, ∑ c : ZMod q, H (put c a) := by
  rw [← Fintype.sum_prod_type' (fun a (c:ZMod q) => H (put c a))]
  symm
  exact Fintype.sum_of_injective (insertions B e) (insertions B e).injective _ _
    (fun z h => if_neg (mt (image e z).mpr h))
    (fun z => (if_pos (in_fiber e z.1 z.2)).symm)

theorem sum_fibers (H : Space n q B → ℝ) :
    ∑ z, H z = (∑ a, ∑ c : ZMod q, H (put c a)) +
      ∑ z, if Single z.1 then 0 else H z := by
  rw [← sum_one_wall e H,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem fiber_le (H : Space n q B → ℝ) (nn : ∀ z, 0 ≤ H z) :
    (∑ a, ∑ c : ZMod q, H (put c a)) ≤ ∑ z, H z := by
  rw [← sum_one_wall e H]
  exact sum_le_sum fun z _ => by split <;> simp [nn]

end ClockNetwork.Wall
