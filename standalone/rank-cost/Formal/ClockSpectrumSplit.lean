import Formal.ClockSpectrumBlocks

/-!
Split a nonzero test into its two projection components. Transported
products can also test each original basis coordinate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection Universal
def bit (a : Bool) : ℝ := if a then 1 else 0

theorem select_rate (z : X → ℂ) (h : weight z=1)
    (F : (X → ℂ) → ℂ) (add : ∀ u v, F (u+v) = F u + F v)
    (w : X → ℂ) (k : F w ≠ 0) :
    ∃ (a : Bool) (u : X → ℂ), Rate z u (bit a) ∧ F u ≠ 0 := by
  let v := dot z w • z
  have j : dot z v = dot z w := by
    rw [show v = dot z w • z from rfl,dot_scale_r,dot_self,h,Complex.ofReal_one,mul_one]
  by_cases e : F v = 0
  · refine ⟨true,w-v,?_,?_⟩
    · simp [Rate,bit,dot_sub_r,j]
    intro u
    exact k (by rw [← sub_add_cancel w v,add,u,e,zero_add])
  refine ⟨false,v,?_,e⟩
  rw [Rate, j]
  simp [v,bit]

variable (A B : Family (ZMod d) X) (α β : Source d) (w : Device d X → ℂ)
variable (l : Flags)
theorem plus_left (x : Source d) :
    sheet A B (α+x) β w l = sheet A B α β w l + sheet A B x β w l := by
  simp [sheet,inputs,pairWave,add_mul,add_smul,sum_add_distrib]

theorem plus_right (x : Source d) :
    sheet A B α (β+x) w l = sheet A B α β w l + sheet A B α x w l := by
  simp [sheet,inputs,pairWave,mul_add,add_smul,sum_add_distrib]

theorem plus_last (u : Device d X → ℂ) :
    sheet A B α β (w+u) l = sheet A B α β w l + sheet A B α β u l := by
  funext ⟨p,m,z⟩
  by_cases k : m=l <;> simp [entry,mul_add,k]

theorem probe (x y : ZMod d) :
    sheet A B (Meter.ket x) (Meter.ket y) w l = fiber A B w (x,y) l := by
  funext ⟨⟨u,v⟩,m,z⟩
  rw [entry]
  by_cases a : x=u <;> by_cases b : y=v <;>
    simp [inputs,pairWave,Meter.ket,fiber,a,b,eq_comm]

end ClockNetwork.Spectrum
