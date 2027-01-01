import GowdyOrbitClockSignal
import GowdyOrbitRead

/-! # Calibrating finitely many missing modes preserves separation of inequivalent profiles -/
noncomputable section
namespace ADM.Gowdy.OrbitClock
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Single Physical OrbitMeter
open OrbitPack (budget reserve reserve_pos)
open Set
open scoped InnerProductSpace
variable {K : Set Single.Point} {X Y : ℕ → ℝ} {r B C δ : ℝ}

open OrbitPilot OrbitRead
open Real (sqrt)
open OrbitPack (distanceSq)
variable {U V : ℕ → ℝ} {b ε : ℝ}

def augmented (S : Finset ℕ) (X Y : ℕ → ℝ) (b A : ℝ) :=
  source (addX S X Y b A) (addY S X Y b A) (width b A) A

theorem power_top (hb : 1 ≤ b) :
    Tendsto (fun A => power (width b A) A) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop (1:ℝ)] with A hA
  exact le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (hb.trans (width_ge hb hA)))

theorem preserved (S : Finset ℕ) (hb : 1 ≤ b)
    (hB : ∀ T, budget T X Y ≤ B) (hC : ∀ T, budget T U V ≤ C)
    (h : ¬ Related X Y U V) :
    Tendsto (fun A => ‖⟪augmented S X Y b A,augmented S U V b A⟫_ℂ‖^2)
      atTop (𝓝 0) := by
  obtain ⟨ε,hε,hgap⟩ := tail_gap h
  let M := max B C + pilotBudget S
  refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_
    ((OrbitPack.envelope_zero M (show 0 < ε/4 by positivity)).comp (power_top hb))
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (width_top hb).eventually (gap_eventually S hε)] with A hA hgood
  have hw := hb.trans (width_ge hb hA)
  have hx := budget_bound S (fun T => (hB T).trans (le_max_left B C)) hw
  have hy := budget_bound S (fun T => (hC T).trans (le_max_right B C)) hw
  exact OrbitLimit.overlap_le (power_ge hw hA) hx hy
    (hgap.mono fun _ hn θ => hgood X Y U V _ θ (hn θ))

#print axioms power_top
#print axioms preserved

end ADM.Gowdy.OrbitClock
