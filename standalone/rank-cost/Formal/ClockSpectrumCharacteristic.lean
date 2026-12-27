import Formal.ClockSpectrumSystem

/-!
The five-word determinant gives a necessary and sufficient test on
the legal subspace. The other three coordinates add at most 1, 2, 3.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

def characteristic (a b r t : ℝ) := secular (t-2-a-b-r) (t-2-b) (t-2-a) (t-3) (t-1)

theorem cast_characteristic (a b r t : ℝ) :
    (characteristic a b r t:ℂ) =
      secular (R:=ℂ) (t-2-a-b-r) (t-2-b) (t-2-a) (t-3) (t-1) := by
  unfold characteristic secular
  push_cast
  rfl

theorem necessary (a b r t : ℝ) (f : Flags → ℂ) (k : f ≠ 0) (w : Solves a b r t f) :
    characteristic a b r t = 0 ∨ t=1+a+b ∨ t=1+b ∨ t=1+a := by
  obtain ⟨q,i,j,p⟩ := (system ..).mp w
  have z : ∀ (x y : ℝ), (x:ℂ) - 1 - y = 0 → x = 1 + y := by
    intro x y g
    apply Complex.ofReal_injective
    push_cast
    linear_combination g
  rcases mul_eq_zero.mp i with u|u
  · right
    left
    apply Complex.ofReal_injective
    push_cast
    linear_combination u
  rcases mul_eq_zero.mp j with g|g
  · exact Or.inr (Or.inr (Or.inl (z _ _ g)))
  rcases mul_eq_zero.mp p with h|h
  · exact Or.inr (Or.inr (Or.inr (z _ _ h)))
  left
  rw [← Complex.ofReal_eq_zero,cast_characteristic]
  apply required _ _ _ _ _ _ _ _ _ _ q
  rintro ⟨s,b,c,d,e⟩
  exact k (funext ((flags_all _).mpr ⟨s,b,c,d,e,u,g,h⟩))

def legalVector (x y z u v : ℂ) : Flags → ℂ
  | (false,false,false) => x
  | (true,false,false) => y
  | (false,true,false) => z
  | (true,true,false) => u
  | (true,true,true) => v
  | _ => 0

theorem possible (a b r t : ℝ) (h : characteristic a b r t=0) :
    ∃ f : Flags → ℂ, f ≠ 0 ∧ Solves a b r t f := by
  rw [← Complex.ofReal_eq_zero,cast_characteristic] at h
  obtain ⟨x,y,z,u,v,m,n⟩ := sufficient _ _ _ _ _ h
  refine ⟨legalVector x y z u v,?_,(system ..).mpr ⟨m,by simp [extra,legalVector]⟩⟩
  intro k
  exact n ⟨congrFun k Offset.start,congrFun k onlyA,congrFun k onlyB,
    congrFun k both,congrFun k stored⟩

end ClockNetwork.Spectrum
