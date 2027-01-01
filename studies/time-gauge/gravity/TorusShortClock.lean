import TorusShortContinuation
import TorusShortCost
import TorusShortRisk

/-! # The same interior energy gap calibrates the two continuations at every spatial resolution -/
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

open AntiWick.Infinite.Packet.Shear (packet packet_unit packet_localized packet_orthogonal)
open AntiWick.Infinite.Occupation (ParticleCap)
open Homogeneous (Clock clock_exists)
variable {g : Fin 5} {p : ℝ}

def frequency (u : Atlas s c) (g : Fin 5) (p : ℝ) :=
  (-4/c)*(u.H (datum s g p) - u.H (s,0,0))

def shear (ρ : TorusQuantum.Width) (g : Fin 5) (p : ℝ) := packet g (value ρ p)

def sufficient (ρ : TorusQuantum.Width) (p h : ℝ) :=
  Real.exp 1 * ‖value ρ p‖^2 + h

theorem preparation (g : Fin 5) (p : ℝ) {h : ℝ} (hh : 0 < h) :
    Uses {(.inl g : AllMode)} h (sufficient ρ p h) (plus ground (shear ρ g p) h) ∧
    Uses {(.inl g : AllMode)} h (sufficient ρ p h) (quad ground (shear ρ g p) h) :=
  devices (by unfold sufficient; positivity) (shear_uses g (value ρ p) hh)

theorem positive_gap (u : Atlas s c) (g : Fin 5) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, u.H (s,0,0) < u.H (datum s g t) := by
  filter_upwards [self_mem_nhdsWithin,(Universal.kinetic u g).eventually
    (lt_mem_nhds (Real.exp_pos _))] with t ht he
  have h0 : t ≠ 0 := ht
  rw [lt_div_iff₀ (sq_pos_of_ne_zero h0),zero_mul] at he
  exact sub_pos.mp he

theorem shared (J : ℝ → Section) (hp : p ≠ 0) (ht : |p| ≤ a/4)
    (he : u.H (s,0,0) < u.H (datum s g p)) :
    let A := choosePath b ρ ha J
    let ν := frequency u g p
    let q := shear ρ g p
    Calibrated A (-4/c) s ν q ∧
    ∀ i : Fin 5, Calibrated (outside b ρ a i A) (-4/c) s ν q := by
  have hl := anchor_zero b ρ ha J
  have hk := anchor b ρ ha J g ht
  have hq : Localized (label ρ g p) (shear ρ g p) := packet_localized g (value_ne ρ hp)
  have ho (h : ℝ) (_ : 0 < h) : ⟪vacuum,shear ρ g p h⟫_ℂ = 0 :=
    packet_orthogonal _ _ _
  have hκ : -4/c ≠ 0 := div_ne_zero (by norm_num) u.branch
  have hs := stable b ρ ha J
  refine ⟨calibrate hs hl hk hq ho hκ he.ne',fun i => ?_⟩
  have h0 := outside_anchor b ρ (g:=g) (t:=0) i ha.pos
    (show Center (choosePath b ρ ha J) s (label ρ g 0) (u.H (s,0,0)) from by simpa using hl)
  rw [label_zero] at h0
  exact calibrate (outside_stable b ρ a i hs) h0
    (outside_anchor b ρ i ha.pos hk) hq ho hκ he.ne'

#print axioms preparation
#print axioms positive_gap
#print axioms shared

end ADM.Quantum.TorusAtlas.Clip.Short
