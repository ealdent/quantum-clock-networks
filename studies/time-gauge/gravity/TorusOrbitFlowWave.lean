import TorusOrbitFlowCylinder

/-! # One circular displacement as a pair of canonical TT displacements -/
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

open AntiWick.Infinite
open LatticeCharge (Site)
open TorusQuantum (Mode)
open TorusAtlas.Clip (time time_mem rawQ_cont rawP_cont check_cont)
variable {R : Finset Site} {B : Detector} {H : Probe (Mode R)} {frame : ScaleTT.Frame}

open TorusAtlas (State shearUnit)
open TorusAtlas.Clip (single single_le identity_on ProfileReduction)
open scoped ContDiff
variable {x p : ℝ → Coord} {g : Fin 5} {t r : ℝ}

open TorusAtlas (wave tone tone_apply)
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
open TorusAtlas.Clip (slots unchanged bound slots_injective encode qr)
open AntiWick.Infinite.Packet.Chart (canonical canonical_eq)
variable {d : TorusAtlas.State}


def chirality (b : Bool) : ℝ := if b then 1 else -1

def rayX (β : ScaleTT.Frame) (i : Site) (b : Bool) (v : ℂ) : Coord :=
  (v.re / β.width i) • wave i 0 + (chirality b * v.im / β.width i) • wave i 1

def rayP (β : ScaleTT.Frame) (i : Site) (b : Bool) (v : ℂ) : Coord :=
  (β.width i * v.im) • wave i 0 + (-(chirality b) * β.width i * v.re) • wave i 1

theorem canonical_add (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (q m y v : Coord) (l : ℝ) :
    canonical β ρ (q + l • y) (m + l • v) =
      canonical β ρ q m + l • canonical β ρ y v := by
  rw [canonical_eq,canonical_eq,canonical_eq]
  funext j
  rcases j with g|⟨i,(_|_)⟩ <;> apply Complex.ext <;>
    simp [encode,qr,TorusAtlas.Clip.pi] <;> ring

theorem canonical_wave (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (i : Site) (b : Bool) (v : ℂ) :
    canonical β ρ (rayX β i b v) (rayP β i b v) = axis (.inr (i,b)) v := by
  rw [canonical_eq]
  funext j
  rcases j with g|⟨j,d⟩
  · simp [rayX,rayP,wave,encode,axis]
    rfl
  by_cases hij : j = i
  · subst j
    have hw := β.pos i
    have he := envelope_pos (idx i 0)
    have eb : envelope (idx i 1) = envelope (idx i 0) := rfl
    have ha : idx i 0 ≠ idx i 1 := by simp [idx]
    cases d <;> cases b <;> apply Complex.ext <;>
      simp [rayX,rayP,wave,tone_apply,encode,axis,chirality,qr,TorusAtlas.Clip.pi,
        Packet.Chart.unitFrame,ha,Ne.symm ha,eb] <;> field_simp <;> ring
  have hne (k l : Fin 2) : idx j k ≠ idx i l := by
    intro e
    exact hij (congrArg LatticeAtlas.site e)
  cases d <;> simp [rayX,rayP,wave,tone_apply,encode,axis,qr,TorusAtlas.Clip.pi,
    hne,hij] <;> rfl

#print axioms canonical_wave
end ADM.Quantum.Osgood
