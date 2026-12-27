import Formal.ClockOffsetUpperState

/-!
Evaluate the mass and all terms on the alternating
profile. The right signs saturate each endpoint bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (q : Top) (v : Device d X → ℂ) (p : Choice d)
variable (h : weight v = 1) (o : dot (initialState A B) v = 0)
include h

theorem high_mass (l : Flags) : weight (alternating A B q v p l) = (q.height l)^2 := by
  rw [alternating,smul_mass,Complex.normSq_ofReal]
  by_cases g : valid l
  · rw [carry_norm A B p l g v,h,mul_one,sq]
  rcases l with ⟨_|_,_|_,_|_⟩ <;> simp [valid,Top.height] at *

theorem high_total : ∑ l, weight (alternating A B q v p l) = q.size := by
  simp only [high_mass A B q v p h]
  rw [flags_sum]
  simp [start,onlyA,onlyB,both,stored,Top.height,Top.size]
  ring

theorem high_source (i : Bool) :
    available (alternating A B q v p) i = q.r^2+q.a^2 := by
  rw [available,flags_sum]
  simp only [high_mass A B q v p h]
  cases i <;> simp [start,onlyA,onlyB,both,stored,Top.height,ready]

include o

theorem high_edges :
    rowCost A B p (alternating A B q v p) =
      q.r^2 + 2*(q.a+q.r)^2 + 2*(q.c+q.a)^2 + (q.e+q.c)^2 := by
  have step (s t : Flags) (u : valid t) (U : Operator (Device d X))
      (r : U (carry A B p s v) = carry A B p t v) :
      weight (alternating A B q v p t - U (alternating A B q v p s)) =
        (q.height t-q.height s)^2 :=
    step_exact _ _ _ _ _ r (wrong_unit A B v p h t u)
  rw [rowCost,rules_sum]
  simp only [residual]
  rw [step start onlyA (Or.inl rfl) (first A p.1) rfl,step start onlyB (Or.inl rfl) (second B p.2) rfl,
    step onlyB both (Or.inl rfl) _ (commute_apply _ _ (disjoint A B p) v),
    step onlyA both (Or.inl rfl) (second B p.2) rfl,step both stored (Or.inr ⟨rfl,rfl⟩) (write (offsets A B)) rfl]
  have f : dot (initialState A B) (alternating A B q v p start) = 0 := by
    rw [alternating,Selection.dot_scale_r]
    change _ * dot _ v = 0
    rw [o,mul_zero]
  rw [f,zero_smul,sub_zero]
  simp only [high_mass A B q v p h]
  simp [Top.height,start,onlyA,onlyB,both,stored]
  ring

theorem high_allowance :
    allowance A B p (alternating A B q v p) = q.level*q.size := by
  rw [allowance,high_edges A B q v p h o,high_source A B q v p h,high_source A B q v p h,
    Top.size,← q.identity]
  ring

end ClockNetwork.Offset
