import TorusPacketTiles

/-! # A single family of exact physical packets through all small positive Planck parameters -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


/-- Simultaneously increase precision and meet a changing small-parameter
condition. No uniform threshold over the finite sections is assumed. -/
theorem choose_level (P : ℝ → ℕ → Prop)
    (hp : ∀ n, ∀ᶠ h in 𝓝[>] (0:ℝ), P h n) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] 0) atTop ∧ ∀ᶠ h in 𝓝[>] 0, P h (N h) := by
  classical
  refine ⟨fun h => Nat.findGreatest (P h) (rounds 1 h),tendsto_atTop.2 ?_,?_⟩
  · intro n
    filter_upwards [(rounds_tend (q:=1) (by decide)).eventually (eventually_ge_atTop n),
      hp n] with h he he' using Nat.le_findGreatest he he'
  · filter_upwards [hp 0] with h he using Nat.findGreatest_spec (Nat.zero_le _) he

def Tile.packet (t : Tile) (h : ℝ) := state t.z h

def Tile.success (t : Tile) (h : ℝ) := probability t.z h

theorem Tile.prepared (t : Tile) (h : ℝ) : Prepared h (t.packet h) :=
  ⟨t.sectionSet,t.z,t.valid,rfl⟩

theorem Tile.unit (t : Tile) {h : ℝ} (hh : 0 < h) : ‖t.packet h‖ = 1 :=
  (t.prepared h).unit hh

/-- Complete finite sections exhaust the modes, zero-padded centers converge in
the product topology, and projection is subexponentially costly. -/
theorem Balanced.family {α : Labels} (ha : Balanced α) :
    ∃ t : ℝ → Tile, Tendsto (fun h => (t h).sectionSet) (𝓝[>] 0) atTop ∧
      Tendsto (fun h => (t h).full) (𝓝[>] 0) (𝓝 α) ∧
      Tendsto (fun h => h * Real.log ((t h).success h)) (𝓝[>] 0) (𝓝 0) ∧
      Initialized α (fun h => (t h).packet h) := by
  obtain ⟨u,hs,he⟩ := ha.tiles
  let P : ℝ → ℕ → Prop := fun h n =>
    dist (h * Real.log ((u n).success h)) 0 < tolerance n ∧
    Controls ((u n).cylinder (tolerance n)) h (tolerance n) ((u n).packet h)
  have hp (n : ℕ) : ∀ᶠ h in 𝓝[>] 0, P h n :=
    (Metric.tendsto_nhds.mp (subexponential (u n).valid) _ (tolerance_pos n)).and
      (finite (u n).valid ((u n).fits (tolerance_pos n)) (tolerance_pos n))
  obtain ⟨N,hN,hP⟩ := choose_level P hp
  have ht := tolerance_zero.comp hN
  refine ⟨fun h => u (N h),hs.comp hN,(full_limit hs he).comp hN,?_,
    ⟨fun h _ => (u (N h)).prepared h,?_⟩⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hP,ht.eventually (gt_mem_nhds hε)] with h hh htol using hh.1.trans htol
  · intro U hu η hη
    filter_upwards [hP,hN.eventually (cylinders_shrink hs he hu),
      ht.eventually (gt_mem_nhds hη)] with h hh hu' hη'
      using hh.2.mono hu' (le_of_lt hη')

theorem Balanced.initialize {α : Labels} (ha : Balanced α) :
    ∃ ψ : ℝ → ↥neutral, Initialized α ψ := by
  obtain ⟨t,_,_,_,hi⟩ := ha.family
  exact ⟨_,hi⟩

theorem Initialized.unit {α : Labels} {ψ : ℝ → ↥neutral} (hi : Initialized α ψ)
    {h : ℝ} (hh : 0 < h) : ‖ψ h‖ = 1 := (hi.prepared h hh).unit hh

#print axioms choose_level
#print axioms Balanced.family
#print axioms Balanced.initialize

end ADM.Quantum.AntiWick.Infinite.Packet
