import GowdyOrbitMeterCompact
import GowdyOrbitLimit
import GowdySingleRisk

/-! # A uniform dial estimate on complete physical states -/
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

def out (X Y : ℕ → ℝ) (r : ℝ) (z : Single.Point) :=
  evolve z.1 z.2 (OrbitLimit.prepared X Y r)

theorem unit (X Y : ℕ → ℝ) (r : ℝ) (z : Single.Point) : ‖out X Y r z‖ = 1 := by
  rw [out,LinearIsometryEquiv.norm_map,OrbitLimit.prepared_unit]

theorem out_limit (hb : ∀ S, budget S X Y ≤ B) (r : ℝ) (z : Single.Point) :
    Tendsto (fun S => OrbitMeter.output S X Y r z) atTop (𝓝 (out X Y r z)) :=
  ((evolve z.1 z.2).continuous.tendsto _).comp
    (OrbitLimit.prepared_net (OrbitLimit.summable_of_budget hb) r)

theorem residual (d : Design K) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : ℕ → ℝ} {r B δ : ℝ}, 1 ≤ r → 0 < δ →
      (∀ i ∈ d.sites, δ ≤ radius X Y i) → (∀ S, budget S X Y ≤ B) →
      ∀ z ∈ K, ∀ j : d.Setting, ‖(OrbitMeter.tests d X Y r j).B (out X Y r z) -
        d.readings z j • out X Y r z‖ ^ 2 ≤ C / (reserve B * r * δ^2) := by
  obtain ⟨D,hD,h⟩ := compact_bound d hK
  refine ⟨D,hD,?_⟩
  intro X Y r B δ hr hδ hradius hb z hz j
  have ht := out_limit hb r z
  apply le_of_tendsto
    (((((OrbitMeter.tests d X Y r j).B.continuous.tendsto _).comp ht).sub
      (ht.const_smul (d.readings z j))).norm.pow 2)
  filter_upwards [eventually_ge_atTop d.sites] with S hS
  exact h hr hS hδ hradius (reserve_pos B) (OrbitPack.weight_lower hr (hb S)) z hz j

#print axioms unit
#print axioms out_limit
#print axioms residual

end ADM.Gowdy.OrbitClock
