import Formal.ClockMonitorReport

/-!
The conditional success after a write can improve
over chance by at most one normalized tolerance.
Without the flag, one response comparison is a
comparison of a label to itself and costs zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (L : Model d X Y) (N : ZMod d → Test d Y) (r : Y → ℂ)
variable (h : weight r = 1) (b : ℝ) (z : 0 ≤ b) (see : Bool)
variable (φ ψ : Source d) (hφ : weight φ = 1) (hψ : weight ψ = 1)
def room (d : ℕ) := 1-1/(d:ℝ)
def limit (d : ℕ) (b : ℝ) (see : Bool) :=
  1/(d:ℝ)+min (room d) (if see then b else room d*b)/5
variable (g : limited L N b see φ ψ)

include g h in
theorem cap : accuracy N r ≤ 1 := by
  rw [accuracy,div_le_iff₀ Event.pos_d,one_mul]
  have s := sum_le_sum (s:=univ) (fun i _ => (range (N i) r (g.1.1 i) h true i).2)
  simpa only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] using s

include h hφ hψ g z
theorem addition (i : ZMod d) :
    chance (N i) r true i ≤ chance (N i) r false 0 +
      (b-(if see then 0 else b * Event.point 0 i)) := by
  have a := necessary L (N i) r φ ψ hφ hψ h (g.1.1 i) b z (g.2.2 i) 0 i
  by_cases w : see
  · rw [if_pos w,sub_zero]; linarith [(abs_le.mp a).2]
  rw [if_neg w,Event.point]
  by_cases e : i=0
  · have k := g.2.1.resolve_left w
    rw [if_pos e,e,chance,chance,k]
    simp
  rw [if_neg e,mul_zero,sub_zero]
  linarith [(abs_le.mp a).2]

theorem gain :
    accuracy N r ≤ 1/(d:ℝ)+(if see then b else room d*b) := by
  have a := sum_le_sum (s:=univ) (fun i _ => addition L N r h b z see φ ψ hφ hψ g i)
  rw [sum_add_distrib,sure N r h g.1,sum_sub_distrib,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul] at a
  have p := Event.pos_d (d:=d)
  rw [accuracy,div_le_iff₀ p]
  refine a.trans_eq ?_
  cases see <;> simp [Event.point,room] <;> field_simp

theorem upper : score L N r ≤ limit d b see := by
  rw [actual L N r h g.1,limit]
  have v := cap L N r h b see φ ψ g
  have k := gain L N r h b z see φ ψ hφ hψ g
  have w : accuracy N r - 1/(d:ℝ) ≤ min (room d) (if see then b else room d*b) :=
    le_min (by unfold room;linarith only [v]) (by linarith only [k])
  rw [show (4:ℝ)/d = 4*(1/(d:ℝ)) by ring]
  linarith only [w]

end ClockNetwork.Monitor
