import Formal.ClockMonitorLast

/-!
The write sends any old pointer label j to j+s
on the bank state of offset s. The same off-diagonal
matrix element transfers inner products on the
pointer-reference space in either direction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection
variable (L : Model d X Y) (M : Test d Y) (r : Y → ℂ)
variable (p : Choice d) (l : Flags) (s j : ZMod d)
variable (φ ψ : Source d) (hφ : weight φ = 1) (hψ : weight ψ = 1)
variable (w : View d Y → ℂ)

theorem pick (u : Lab d X Y → ℂ) :
    dot (put L p l s w) u =
      ∑ y, dot (sect (put L p l s w) y p l) (sect u y p l) := by
  have a : dot (put L p l s w) u = ∑ y,
      dot (fun x => put L p l s w (x,y)) (fun x => u (x,y)) := by
    rw [dot,Fintype.sum_prod_type,sum_comm];rfl
  rw [a]
  refine sum_congr rfl fun y _ => ?_
  rw [Offset.split_dot,sum_eq_single p]
  · rw [sum_eq_single l]
    · intro m _ k
      change dot (sect (put L p l s w) y p m) _ = _
      rw [put_section]
      simp [k,dot]
    simp
  · intro q _ k
    refine sum_eq_zero fun m _ => ?_
    change dot (sect (put L p l s w) y q m) _ = _
    rw [put_section]
    simp [k,dot]
  simp

theorem translation (y : Y) :
    sect (put L p stored s (packet (j+s) r)) y p stored =
      Offset.write (offsets L.A L.B) (sect (put L p both s (packet j r)) y p both) := by
  have e (i : ZMod d) (a : Flags) :
      sect (put L p a s (packet i r)) y p a = r y • signal L.A L.B s i := by
    rw [put_section,if_pos ⟨rfl,rfl⟩]
    funext z
    simp only [signal,Offset.attach,packet,Apparatus.product,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,e,map_smul,read_signal]

include hφ hψ
theorem to_last :
    dot (put L p stored s w) (jointLaw L φ ψ (put L p both s (packet j r))) =
      -(L.a:ℂ) * dot w (packet (j+s) r) := by
  rw [← put_inner L p stored s w (packet (j+s) r),pick,pick L p stored s w,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [last L p s _ _ hφ hψ,dot_scale_r,translation]

theorem from_first :
    dot (put L p stored s (packet (j+s) r)) (jointLaw L φ ψ (put L p both s w)) =
      -(L.a:ℂ) * dot (packet j r) w := by
  rw [← put_inner L p both s (packet j r) w,pick,pick L p both s (packet j r),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [last L p s _ _ hφ hψ,dot_scale_r,translation,(write_unitary _).1]

end ClockNetwork.Monitor
