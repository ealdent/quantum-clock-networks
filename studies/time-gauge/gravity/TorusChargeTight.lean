import TorusChargeTightMoment
import TorusPacketCharge

/-! # Charge-tight preparations and the exact torus vacuum constraint -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {α : Labels} {ψ : ℝ → ↥neutral}

/-- A balanced label is precisely one that has a localized neutral
preparation with vanishing signed charge tails in probability. -/
theorem balanced_iff_exists_charge_tight (α : Labels) :
    Balanced α ↔ ∃ ψ : ℝ → ↥neutral, Localized α ψ ∧ ChargeTight ψ := by
  constructor
  · intro hb
    obtain ⟨ψ,hψ⟩ := hb.initialize
    exact ⟨ψ,hψ.localized,hψ.localized.balanced_iff_charge_tight.mp hb⟩
  · rintro ⟨ψ,hψ,ht⟩
    exact hψ.balanced_of_charge_tight ht

namespace Chart
open TorusAtlas (Atlas Ball)
open Charge
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
variable {s c : ℝ} {d : TorusAtlas.State} (u : Atlas s c)

/-- The signed charge at omitted sites measures the exact remaining chart
constraint, component by component. First fix a large section, then take h small. -/
theorem outside_recovers_charge (hd : Ball s u.t d)
    (hp : Localized (canonical b ρ d.2.1 d.2.2) ψ) (j : I) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ S in (atTop : Filter (Finset Site)), ∀ᶠ p in occupationLaw ψ,
      |outside S j p - u.charge d j| < r := by
  have ht : Tendsto (fun S => -drift (canonical b ρ d.2.1 d.2.2) S j)
      atTop (𝓝 (u.charge d j)) := by
    simp_rw [drift_eq]
    have hsum : Tendsto (fun S : Finset Site =>
        ∑ a ∈ S, paired (canonical b ρ d.2.1 d.2.2) j a) atTop (𝓝 (-u.charge d j)) :=
      sum b ρ u hd j
    simpa only [neg_neg] using hsum.neg
  have he := (ht.sub_const (u.charge d j)).abs
  rw [sub_self,abs_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds hr)] with S hs
  exact ((hp.outside_limit S j).sub_const (u.charge d j)).abs.eventually (gt_mem_nhds hs)

/-- On exact chart data the constraint is equivalent to charge tightness
of any given localized family. -/
theorem vacuum_iff_charge_tight (hd : Ball s u.t d)
    (hp : Localized (canonical b ρ d.2.1 d.2.2) ψ) :
    LatticeExact.Vacuum c (u.z d) (u.W d) ↔ ChargeTight ψ :=
  (balanced_iff b ρ u hd).symm.trans hp.balanced_iff_charge_tight

theorem vacuum_of_charge_tight (hd : Ball s u.t d)
    (hp : Localized (canonical b ρ d.2.1 d.2.2) ψ) (ht : ChargeTight ψ) :
    LatticeExact.Vacuum c (u.z d) (u.W d) :=
  (vacuum_iff_charge_tight b ρ u hd hp).mpr ht

theorem vacuum_iff_exists_charge_tight (hd : Ball s u.t d) :
    LatticeExact.Vacuum c (u.z d) (u.W d) ↔
    ∃ ψ : ℝ → ↥neutral, Localized (canonical b ρ d.2.1 d.2.2) ψ ∧ ChargeTight ψ :=
  (balanced_iff b ρ u hd).symm.trans (balanced_iff_exists_charge_tight _)

theorem vacuum_of_moment_bound (hd : Ball s u.t d)
    (hp : Localized (canonical b ρ d.2.1 d.2.2) ψ) {δ B : ℝ} (hδ : 0 < δ)
    (hm : ∃ᶠ h in 𝓝[>] (0:ℝ), MeanBound (powerWeight δ) (ψ h).val h B) :
    LatticeExact.Vacuum c (u.z d) (u.W d) :=
  (balanced_iff b ρ u hd).mp (hp.balanced_of_frequent_moment_bound hδ hm)

end Chart

#print axioms balanced_iff_exists_charge_tight
#print axioms Chart.outside_recovers_charge
#print axioms Chart.vacuum_iff_charge_tight
#print axioms Chart.vacuum_of_charge_tight
#print axioms Chart.vacuum_iff_exists_charge_tight
#print axioms Chart.vacuum_of_moment_bound

end ADM.Quantum.AntiWick.Infinite.Packet
