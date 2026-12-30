import TorusDefectChart

/-! # A vacuum slice is propagated to every localized quantum endpoint -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite.Packet.Chart (canonical)
open Short (Section choosePath frame)
variable {ψ φ : ℝ → ↥neutral} {d d' : TorusAtlas.State}
    {ha : Window u a} {q : ℝ} {j : I}

def StateAt (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)
    (J : ℝ → Section) (r t : ℝ) (ψ : ℝ → ↥neutral) (h : ℝ) :=
  (choosePath b ρ ha J h).U ((-4/c)/h) r t (ψ h)

theorem path_moves (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)
    (J : ℝ → Section) (r t : ℝ) (hp : ∀ h > 0, ‖ψ h‖ = 1) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Moves ha (|(-4/c)| * |t-r|) h (ψ h)
      (StateAt b ρ ha J r t ψ h) := by
  filter_upwards [self_mem_nhdsWithin] with h hh
  refine ⟨hp h hh,Short.frame b h,ρ,J h,-4/c,r,t,le_rfl,?_⟩
  unfold StateAt choosePath
  cases J h <;> rfl

theorem Escaped.at_time (ht : Escaped ψ j q) (hp : ∀ h > 0, ‖ψ h‖ = 1)
    (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)
    (J : ℝ → Section) (r t : ℝ) :
    Escaped (StateAt b ρ ha J r t ψ) j q :=
  ht.motion (path_moves b ρ ha J r t hp)

theorem vacuum_at_time {J : ℝ → Section} {r t : ℝ}
    (hd : Ball s u.t d) (hd' : Ball s u.t d')
    (hp : Localized (canonical b ρ d.2.1 d.2.2) ψ)
    (hq : Localized (canonical b ρ d'.2.1 d'.2.2) (StateAt b ρ ha J r t ψ)) :
    LatticeExact.Vacuum c (u.z d) (u.W d) ↔ LatticeExact.Vacuum c (u.z d') (u.W d') := by
  rw [u.vacuum_iff hd,u.vacuum_iff hd',
    conserved hd hd' hp hq (path_moves b ρ ha J r t hp.unit)]

#print axioms path_moves
#print axioms Escaped.at_time
#print axioms vacuum_at_time

end ADM.Quantum.TorusAtlas.Clip.Defect
