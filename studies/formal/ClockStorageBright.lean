import Formal.ClockStorageFree

/-!
Exclude the antisymmetric dark vector by a scalar test.
A legal solution then has nonzero amplitude at the stored word.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

open Spectrum
def Lit (a b r t : ℝ) := characteristic a b r t = 0 ∧ 2*t ≠ 4+a+b
def OnlyLast (f : Flags → ℂ) := f stored ≠ 0 ∧
  ∀ l : Flags, l.2.2 = true → l ≠ stored → f l = 0

theorem bright {a b r t : ℝ} (h : Lit a b r t) :
    ∃ f : Flags → ℂ, Solves a b r t f ∧ OnlyLast f := by
  obtain ⟨c,g⟩ := h
  rw [← Complex.ofReal_eq_zero,cast_characteristic] at c
  obtain ⟨x,y,z,u,v,s,n⟩ := sufficient _ _ _ _ _ c
  refine ⟨legalVector x y z u v,(Spectrum.system ..).mpr ⟨s,by simp [extra,legalVector]⟩,
    ?_,?_⟩
  · change v ≠ 0
    obtain ⟨_,p,q,m,k⟩ := s
    intro e
    have zu : u = 0 := by simpa [e] using k
    have yz : y+z = 0 := by linear_combination m - (t-3)*zu - e
    have w : ((t:ℂ)-2-b+(t-2-a))*y = 0 := by
      linear_combination p - q + (t-2-a)*yz
    have zy : y = 0 := by
      apply (mul_eq_zero.mp w).resolve_left
      intro j
      apply g
      apply Complex.ofReal_injective
      push_cast
      linear_combination j
    exact n ⟨by simpa [zy,zu] using p,zy,by simpa [zy] using yz,zu,e⟩
  rintro ⟨_|_,_|_,_|_⟩ <;> simp [legalVector,stored]

end ClockNetwork.Storage
