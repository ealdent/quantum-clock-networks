import Formal.ClockSpectrumFiber

/-!
Resolve the projection onto the complement of a normalized state.
The initial and forbidden-word constraints are diagonal in these tests.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection Universal

def Rate (z w : X → ℂ) (r : ℝ) := w - dot z w • z = (r:ℂ) • w

theorem project (z v w : X → ℂ) (r : ℝ) (h : weight z = 1) (g : Rate z w r) :
    dot (w-dot z w • z) (v-dot z v • z) = (r:ℂ) * dot w v := by
  have t : dot z (v-dot z v • z) = 0 := by
    rw [dot_sub_r,dot_scale_r,dot_self,h,Complex.ofReal_one,mul_one,sub_self]
  calc
    _ = dot (w-dot z w • z) v := by rw [dot_sub_l,dot_scale_l,t,mul_zero,sub_zero,
          dot_sub_r,dot_sub_l,dot_scale_l,dot_scale_r,dual z w,mul_comm]
    _ = _ := by rw [g,dot_scale_l,Complex.conj_ofReal]

variable (A B : Family (ZMod d) X) (w : Device d X → ℂ) (p : Choice d) (l : Flags)
variable (v : Space d X → ℂ)
theorem root (r : ℝ) (g : Rate (initialState A B) w r) :
    dot (Offset.residual A B p (row (fiber A B w p l) p) .initial)
        (Offset.residual A B p (row v p) .initial) =
      if Offset.start = l then (r:ℂ) * dot (fiber A B w p l) v else 0 := by
  rw [Offset.residual,Offset.residual,slice,pick]
  by_cases k : Offset.start = l
  · subst l
    rw [if_pos ⟨rfl,rfl⟩,if_pos rfl,show track A B p Offset.start = 1 by
      simp [track,valid,Offset.start,carry],Module.End.one_apply]
    exact project _ _ _ r (signal_unit ..) g
  simp [k,dot]

theorem tax (m : Flags) :
    dot (row (fiber A B w p l) p m) (row v p m) =
      if m = l then dot (fiber A B w p l) v else 0 := by
  rw [slice,pick]
  by_cases k : m=l
  · simp [k]
  simp [k,dot]

end ClockNetwork.Spectrum
