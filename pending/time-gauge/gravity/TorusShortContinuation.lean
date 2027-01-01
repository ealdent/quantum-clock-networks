import TorusShortAnchor

/-! # Exterior changes can alter finite-h signals but preserve the calibrated limit -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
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

variable {s c a : ℝ} {u : Atlas s c}
open AntiWick.Infinite.Packet.Chart (canonical canonical_eq unitFrame quantumFrame scaled_op
  scaled_symbol rawQ_scale rawP_scale)
open Homogeneous (datum datum_eq)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)

open Choice (bump bump_germ add_meas add_bd add_inv add_physical)
variable {A : Family} {g : Fin 5} {L t : ℝ}

def outside (a : ℝ) (i : Fin 5) (A : Family) : Family :=
  fun h => Choice.shift (frame b h) ρ a i (A h)

theorem outside_stable (a : ℝ) (i : Fin 5) (hs : Stable A s) :
    Stable (outside b ρ a i A) s := by
  intro ε he
  obtain ⟨δ,hd,hg⟩ := hs ε he
  refine ⟨δ,hd,fun h hh v hv => ?_⟩
  simp only [outside,Choice.shift,add_sub_add_right_eq_sub]
  exact hg h hh v hv

theorem outside_bump (a : ℝ) (i : Fin 5) {h : ℝ} (hh : 0 < h) (z : Labels) :
    bump (frame b h) ρ a i z = bump (unitFrame b) ρ a i (Real.sqrt h • z) := by
  rw [frame_eq _ hh,Choice.bump_raw,Choice.bump_raw]
  change Choice.gate a ((rawQ b ρ (Real.sqrt h) z).1 i) =
    Choice.gate a ((rawQ b ρ 1 (Real.sqrt h • z)).1 i)
  rw [rawQ_scale]

theorem outside_anchor (i : Fin 5) (ha' : 0 < a)
    (hc : Center A s (label ρ g t) L) :
    Center (outside b ρ a i A) s (label ρ g t) L := by
  obtain ⟨f,hf,C,hb,hi,he,hm⟩ := hc
  let d := unitFrame b
  refine ⟨fun h z => f h z + bump d ρ a i z,
    fun h => add_meas d ρ _ (hf h) a i,C+1,fun h => add_bd d ρ _ (hb h) a i,
    fun h => add_inv d ρ _ (hi h) a i,?_,?_⟩
  · intro ε hε
    obtain ⟨U,hU,hg⟩ := he ε hε
    have hz : (rawQ d ρ d.unit (label ρ g t)).1 i ≤ a := by
      rw [label_eq (s:=s) b,canonical_eq]
      change (rawQ d ρ d.unit (encode d ρ 0 (datum s g t).2.2)).1 i ≤ a
      rw [decodeQ]
      exact ha'.le
    let V := {z | bump d ρ a i z = 0}
    have hV : V ∈ 𝓝 (label ρ g t) := bump_germ d ρ ha' i _ hz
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

#print axioms outside_stable
#print axioms outside_anchor

end ADM.Quantum.TorusAtlas.Clip.Short
