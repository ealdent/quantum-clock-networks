import TorusWaveReadArms

/-! # A continuation common to every packet with no homogeneous displacement -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveRead
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open Choice (bump bump_germ add_meas add_bd add_inv add_physical)
open AntiWick.Infinite.Packet.Chart (unitFrame)

theorem unchanged (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) {A : Family} {L : ℝ}
    {α : Labels} (i : Fin 5) (ha' : 0 < a) (hz' : α (.inl i) = 0)
    (hc : Center A s α L) :
    Center (outside b ρ a i A) s α L := by
  obtain ⟨f,hf,C,hb,hi,he,hm⟩ := hc
  let d := unitFrame b
  refine ⟨fun h z => f h z + bump d ρ a i z,
    fun h => add_meas d ρ _ (hf h) a i,C+1,fun h => add_bd d ρ _ (hb h) a i,
    fun h => add_inv d ρ _ (hi h) a i,?_,?_⟩
  · intro ε hε
    obtain ⟨U,hU,hg⟩ := he ε hε
    have hz : (rawQ d ρ d.unit α).1 i ≤ a := by simpa [rawQ,hz'] using ha'.le
    let V := {z | bump d ρ a i z = 0}
    have hV : V ∈ 𝓝 α := bump_germ d ρ ha' i _ hz
    refine ⟨U ∩ V,inter_mem hU hV,?_⟩
    filter_upwards [hg] with h hh z hz'
    rw [show bump d ρ a i z = 0 from hz'.2,add_zero]
    exact hh z hz'.1
  · intro h hh
    simp only [outside,Choice.shift,hm _ hh]
    unfold AntiWick.Infinite.Packet.observable
    rw [add_physical]
    congr 1
    funext z
    rw [outside_bump b ρ a i hh]
    rfl


theorem shifted_center (t : Test u a i j k d) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    {J : ℝ → Section} (hJ : ∀ᶠ h in 𝓝[>] (0:ℝ), Covers i j k (J h))
    (g : Fin 5) (w : Corner) :
    Center (outside b ρ a g (choosePath b ρ t.window J)) s (cornerLabel b ρ i j k d w)
      (cornerEnergy u i j k d w) :=
  unchanged b ρ g t.window.pos ((t.at_corner b ρ w).shear _) (t.center b ρ J hJ w)

#print axioms unchanged
#print axioms shifted_center

end ADM.Quantum.TorusAtlas.Clip.WaveRead
