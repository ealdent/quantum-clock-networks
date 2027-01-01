import TorusSectorCarrier

/-! # No escaped momentum is equivalent to vacuum support over a whole window -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open TensorForm (Index)
open Chart (canonical)
variable {s c a : ℝ} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

variable {r : ℝ}

theorem carrier_time (hr : |r-s| ≤ a) {z : Labels} :
    z ∈ carrier b ρ a ↔ ∃ x p : Coord,
      (r,x,p) ∈ domain s a ∧ canonical b ρ x p = z := by
  rw [carrier_iff b ρ ((abs_nonneg _).trans hr) r]
  simp only [domain_iff,sub_self,abs_zero,and_iff_right ((abs_nonneg _).trans hr),
    and_iff_right hr]

theorem carrier_bound (ha : Window u a) : Controlled (carrier b ρ a) u.t := by
  intro z hz j i
  obtain ⟨x,p,hd,rfl⟩ := (carrier_iff b ρ ha.pos.le s).mp hz
  exact SymbolTest.controlled b ρ (ha.inside _ hd) j i

def vacuumSet (u : Atlas s c) (a r : ℝ) : Set Labels :=
  {z | ∃ x p : Coord, (r,x,p) ∈ domain s a ∧ canonical b ρ x p = z ∧
    LatticeExact.Vacuum c (u.z (r,x,p)) (u.W (r,x,p))}

theorem vacuum_fiber (ha : Window u a) (hr : |r-s| ≤ a) :
    fiber u.t 0 (carrier b ρ a) = vacuumSet b ρ u a r := by
  ext z
  change (z ∈ carrier b ρ a ∧ ∀ j, SymbolTest.test u.t j z = -(0 : I → ℝ) j) ↔ _
  rw [carrier_time b ρ hr]
  constructor
  · rintro ⟨⟨x,p,hd,rfl⟩,h⟩
    have hb := ha.inside _ hd
    refine ⟨x,p,hd,rfl,(u.vacuum_iff hb).mpr (funext (fun j => ?_))⟩
    exact neg_injective ((SymbolTest.test_on_chart b ρ hb j).symm.trans (h j))
  rintro ⟨x,p,hd,rfl,hv⟩
  exact ⟨⟨x,p,hd,rfl⟩,fun j => (SymbolTest.vacuum_zero b ρ (ha.inside _ hd) hv j).trans
    (neg_zero.symm)⟩

theorem vacuum_iff (ha : Window u a) (hr : |r-s| ≤ a) :
    Supported (vacuumSet b ρ u a r) ψ ↔
      Supported (carrier b ρ a) ψ ∧ ∀ j, Escaped ψ j 0 := by
  rw [← vacuum_fiber b ρ ha hr]
  constructor
  · intro hp
    have hK := hp.enlarge (show fiber u.t 0 (carrier b ρ a) ⊆ carrier b ρ a from
      fun _ hz => hz.1)
    exact ⟨hK,(support_iff _ _ (carrier_compact b ρ a) (carrier_bound b ρ ha) hK).mpr hp⟩
  exact fun h => (support_iff _ _ (carrier_compact b ρ a) (carrier_bound b ρ ha) h.1).mp h.2

#print axioms carrier_time
#print axioms carrier_bound
#print axioms vacuum_fiber
#print axioms vacuum_iff

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
