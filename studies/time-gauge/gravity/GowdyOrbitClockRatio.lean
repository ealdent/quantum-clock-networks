import GowdyOrbitClockReader
import GowdyOrbitPilot

/-! # Estimate the geometric area ratio with the original occupied modes -/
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

open Weyl (Time)
open OrbitPilot
open Real (sqrt)

/-- Ratio of endpoint areas, including the diagonal. -/
def ratio (z : Single.Point) := z.2.val / z.1.val

theorem identifiable (K : Set Single.Point) : Identifiable K ratio := by
  refine ⟨((continuous_subtype_val.comp continuous_snd).div
    (continuous_subtype_val.comp continuous_fst) (fun z => z.1.property.ne')).continuousOn,?_⟩
  intro z _ w _ h
  rcases h with rfl | ⟨a,b⟩
  · rfl
  rw [ratio,ratio,a,b,div_self z.2.property.ne',div_self w.2.property.ne']

theorem ratio_rate (d : Design K) (hK : IsCompact K) (x y : ℝ → ℕ → ℝ) (w : ℝ → ℝ)
    (hw : ∀ A, 1 ≤ A → 1 ≤ w A)
    (hm : ∀ A, 1 ≤ A → ∀ i ∈ d.sites, 1/w A ≤ radius (x A) (y A) i)
    (hb : ∀ A, 1 ≤ A → ∀ S, budget S (x A) (y A) ≤ B) :
    Reports K (fun A => source (x A) (y A) (w A) A)
      (fun A => reader d hK (x A) (y A) (w A) A) ratio :=
  (faithful d hK x y w hw hm hb).reports (within d hK x y w) hK (identifiable K)

theorem unmodified (d : Design K) (hK : IsCompact K) (hb : ∀ S, budget S X Y ≤ B)
    (hρ : ∀ i ∈ d.sites, 0 < radius X Y i) :
    ∃ w : ℝ, 1 ≤ w ∧ Reports K (fun A => source X Y w A)
      (fun A => reader d hK X Y w A) ratio := by
  have hg : ∀ᶠ w : ℝ in atTop, ∀ i ∈ d.sites, 1/w ≤ radius X Y i := by
    refine (eventually_all_finset d.sites).mpr ?_
    intro i hi
    exact (tendsto_const_nhds.div_atTop tendsto_id).eventually (ge_mem_nhds (hρ i hi))
  obtain ⟨w,hw,h⟩ := ((eventually_ge_atTop 1).and hg).exists
  exact ⟨w,hw,ratio_rate d hK (fun _ => X) (fun _ => Y) (fun _ => w)
    (fun _ _ => hw) (fun _ _ => h) (fun _ _ => hb)⟩

#print axioms identifiable
#print axioms ratio_rate
#print axioms unmodified

end ADM.Gowdy.OrbitClock
