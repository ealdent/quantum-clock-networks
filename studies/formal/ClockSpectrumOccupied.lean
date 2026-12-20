import Formal.ClockSpectrumSynthesis

/-!
Both rates can be occupied whenever the corresponding register has
at least two coordinates. A product of nonzero directions gives a
nonzero physical mode on every nonempty scalar block.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection
theorem active {D : Type} (z : D → ℂ) (n : z ≠ 0) : ∃ i, z i ≠ 0 := by
  by_contra! h
  exact n (funext h)

theorem directions [Nontrivial X] (z : X → ℂ) (h : weight z=1) (a : Bool) :
    ∃ u : X → ℂ, u ≠ 0 ∧ Rate z u (bit a) := by
  have t : z ≠ 0 := by rw [Ne,← weight_zero,h]; norm_num
  cases a
  · exact ⟨z,t,by simp [Rate,bit,dot_self,h]⟩
  obtain ⟨j,v⟩ := active z t
  obtain ⟨i,k⟩ := exists_ne j
  let w := Meter.ket i
  have g : dot z (w-dot z w • z) = 0 := by
    rw [dot_sub_r,dot_scale_r,dot_self,h,Complex.ofReal_one,mul_one,sub_self]
  refine ⟨w-dot z w • z,?_,by rw [Rate,g];simp [bit]⟩
  intro e
  have m := congrFun (sub_eq_zero.mp e) j
  have c : dot z w = 0 := by
    apply (mul_eq_zero.mp (show dot z w * z j = 0 by
      simpa [w,Meter.ket,k,Ne.symm k] using m.symm)).resolve_right v
  have b := congrFun (sub_eq_zero.mp e) i
  rw [c,zero_smul] at b
  simp [w,Meter.ket] at b

variable (A B : Family (ZMod d) X)
variable {α β : Source d} {w : Device d X → ℂ} {f : Flags → ℂ}

theorem occupied (a : α ≠ 0) (b : β ≠ 0) (c : w ≠ 0) (j : f ≠ 0) :
    mode A B α β w f ≠ 0 := by
  obtain ⟨x,hx⟩ := active α a
  obtain ⟨y,hy⟩ := active β b
  obtain ⟨l,hl⟩ := active f j
  have m : track A B (x,y) l w ≠ 0 := by
    intro e
    exact c ((LinearMap.injective_iff_surjective.mpr (onto A B (x,y) l))
      (e.trans (map_zero _).symm))
  obtain ⟨z,hz⟩ := active _ m
  intro t
  have g := congrFun t ((x,y),l,z)
  rw [mode,sum_apply,sum_eq_single l] at g
  · simp [entry,inputs,pairWave,hx,hy,hl,hz] at g
  · intro i _ e
    simp [entry,Ne.symm e]
  simp

end ClockNetwork.Spectrum
