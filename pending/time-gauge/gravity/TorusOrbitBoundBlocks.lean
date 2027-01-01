import TorusOrbitBoundInterior

/-! # One real standing pair or one homogeneous pair -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

open TorusSpace (Point axis)
open TorusAtlas (State project includeFinite)
open TorusAtlas.Clip (domain compact compactSet distance_zero turned data_mem mem_compactSet)
open TorusQuantum (action)
open TorusModuli (Input)

variable {e : ChartState → ℝ} {K : Set ChartState} {d : ChartState}
open TorusAtlas.Clip (time_eq cutoff_mem)

open TorusAtlas (wave shearUnit tone_apply keep keep_apply cutoff_apply)
open TorusAtlas.Clip (Slots slots slots_injective bound_hom bound_wave rawQ rawP single
  Plane sqLength ProfileReduction factor_smooth sumLabel diffLabel)
open LatticeAtlas (envelope envelope_pos site)
open LatticeCharge (idx)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open scoped ContDiff

variable {L N M A₀ L₀ : Differential} {i : Site} {x p : Slots} {J B : ℝ}


open TorusAtlas.Smooth (dominated sum_zero)
open TorusAtlas.Clip (uniform_sections)

open TorusAtlas.Clip (identity_on)
variable {x₀ p₀ : Coord}


/-- A shear is a single real pair. Each site has two real pairs. -/
abbrev Band := Fin 5 ⊕ Site

def basisBand : Band → Fin 2 → Coord
  | .inl g => fun k => if k = 0 then shearUnit g else 0
  | .inr i => wave i

def clippedBand (a : ℝ) (x : Slots) : Band → Fin 2 → Coord
  | .inl g => fun k => if k = 0 then clipSingle a x g else 0
  | .inr i => waveVector a x i

def bandGap (q q₀ : Coord) : Band → ℝ
  | .inl g => |(slots q).1 g - (slots q₀).1 g|
  | .inr i => |(slots q).2 i 0 - (slots q₀).2 i 0| +
              |(slots q).2 i 1 - (slots q₀).2 i 1|

def jointGap (d z : ChartState) (b : Band) :=
  bandGap d.2.1 z.2.1 b + bandGap d.2.2 z.2.2 b

theorem bandGap_nonneg (q q₀ : Coord) (b : Band) : 0 ≤ bandGap q q₀ b := by
  cases b <;> simp only [bandGap] <;> positivity

theorem jointGap_nonneg (d z : ChartState) (b : Band) : 0 ≤ jointGap d z b :=
  add_nonneg (bandGap_nonneg _ _ _) (bandGap_nonneg _ _ _)

theorem clippedBand_near (ha : 0 < a) (hx : ‖x₀‖ ≤ a/4) {b : Band}
    (he : bandGap (TorusAtlas.Clip.bound ha x) x₀ b < a/16) (k : Fin 2) :
    clippedBand a x b k = basisBand b k := by
  cases b with
  | inl g => rw [clippedBand,basisBand,clipSingle_near ha hx (g:=g) he]
  | inr i =>
    refine waveVector_near ha hx (fun b => ?_) k
    rw [bandGap] at he
    fin_cases b
    · exact lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) he
    exact lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) he

theorem clippedBand_zero (ha : 0 < a) (b : Band) (k : Fin 2) :
    clippedBand a 0 b k = basisBand b k := by
  cases b <;> simp [clippedBand,basisBand,waveVector_zero ha,clipSingle_zero ha]

def posBand (L : Differential) (b : Band) :=
  |L (0,basisBand b 0,0)| + |L (0,basisBand b 1,0)|

def momBand (L : Differential) (b : Band) :=
  |L (0,0,basisBand b 0)| + |L (0,0,basisBand b 1)|

def magBand (L : Differential) (b : Band) := posBand L b + momBand L b

theorem posBand_nonneg (L : Differential) (b : Band) : 0 ≤ posBand L b :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem momBand_nonneg (L : Differential) (b : Band) : 0 ≤ momBand L b :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem magBand_nonneg (L : Differential) (b : Band) : 0 ≤ magBand L b :=
  add_nonneg (posBand_nonneg _ _) (momBand_nonneg _ _)

def bandDar (a : ℝ) (x p : Slots) (L M : Differential) (b : Band) :=
  ∑ k : Fin 2, dar L M (clippedBand a x b k) (clippedBand a p b k)

theorem bandDar_near (ha : 0 < a) (hx : ‖x₀‖ ≤ a/4) (hp : ‖p₀‖ ≤ a/4)
    {r t : ℝ} {b : Band} (he : jointGap (world r t ha x p) (r+t,x₀,p₀) b < a/16) :
    bandDar a x p L M b = bandDar a 0 0 L M b := by
  have hq : bandGap (TorusAtlas.Clip.bound ha x) x₀ b < a/16 :=
    (le_add_of_nonneg_right (bandGap_nonneg _ _ _)).trans_lt he
  have hm : bandGap (TorusAtlas.Clip.bound ha p) p₀ b < a/16 :=
    (le_add_of_nonneg_left (bandGap_nonneg _ _ _)).trans_lt he
  simp only [bandDar,clippedBand_near ha hx hq,clippedBand_near ha hp hm,clippedBand_zero ha]

#print axioms bandDar_near
end ADM.Quantum.Osgood
