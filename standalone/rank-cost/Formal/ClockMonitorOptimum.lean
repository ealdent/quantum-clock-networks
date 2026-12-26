import Formal.ClockMonitorRate

/-!
The two access rules give different exact optima.
The same meter attains each optimum for one setting
and for simultaneous tests of all settings and groups.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (b : ℝ) (z : 0 ≤ b) (see : Bool)
variable (L : Model d X Y) (G : Operator (X × X)) (free : L.free = Witness.joined G 0)
variable (r : Y → ℂ) (h : weight r = 1)
variable (φ ψ : Source d) (hφ : weight φ = 1) (hψ : weight ψ = 1)
def winner (Y : Type) (i : ZMod d) := menu (coin see (rate b see d)) Y i

include h in
theorem written : accuracy (winner (d:=d) b see Y) r =
    1/(d:ℝ) + rate b see d * room d := by
  have g (i : ZMod d) : chance (winner b see Y i) r true i =
      rate b see d + (1-rate b see d)/(d:ℝ) := by
    rw [winner,menu,read_table r h]
    simp [coin,portion,Event.point]
  have x := Event.pos_d (d:=d)
  simp only [accuracy,g,sum_const,card_univ,ZMod.card,nsmul_eq_mul,room]
  field_simp
  ring

include d2 z free
theorem allowed : protectedAll L (winner b see Y) b see :=
  all_events _ b see L G free (optimal_coin d2 b z see)

include h
theorem achieved : score L (winner b see Y) r = limit d b see := by
  rw [actual L _ r h (allowed d2 b z see L G free).1,written b see r h,
    good_rate d2 b see,limit]
  ring

include hφ hψ in
theorem best_single :
    IsGreatest {p | ∃ N, limited L N b see φ ψ ∧ score L N r = p} (limit d b see) := by
  refine ⟨⟨_,restrict L _ b see φ ψ hφ hψ (allowed d2 b z see L G free),
    achieved d2 b z see L G free r h⟩,?_⟩
  rintro _ ⟨N,j,rfl⟩
  exact upper L N r h b z see φ ψ hφ hψ j

theorem best :
    IsGreatest {p | ∃ N, protectedAll L N b see ∧ score L N r = p} (limit d b see) := by
  refine ⟨⟨_,allowed d2 b z see L G free,achieved d2 b z see L G free r h⟩,?_⟩
  rintro _ ⟨N,j,rfl⟩
  let α : Source d := Meter.ket 0
  have k : weight α = 1 := ket_unit _
  exact upper L N r h b z see α α k k (restrict L N b see α α k k j)

end ClockNetwork.Monitor
