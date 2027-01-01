import TorusCanonicalAutonomousFidelity
/-! # The assembled two-trigger apparatus with a persistent record -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 850000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


variable (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ)
    (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a)

abbrev Store := Book (enlarged (cells R h k) (.inr ()) (extra k))
abbrev Ticket := Option (Reports R h k)

def archive := pad (program R n q d y h β r t l v k g f) (.inr ()) (extra k)

/-- A single input in the physical constrained sector, with no prepared outcome. -/
def planted : Fock.Space →ₗᵢ[ℂ] Store R h k :=
  (encode (archive R n q d y h β r t l v k g f)
    (longer (circuit R n q d y h β r t l v k g f) (.inr ()) (extra k))).comp
    (Successive.seat R h β (g 0))

def legend : ∀ j, enlarged (cells R h k) (.inr ()) (extra k) j → Ticket R h k :=
  stamp (cells R h k) (.inr ()) (extra k)

theorem planted_zero (x : Fock.Space) :
    constraint (archive R n q d y h β r t l v k g f)
      (planted R n q d y h β r t l v k g f x) = 0 :=
  idle_zero (solved R n q d y h β r t l v k g f) (.inr ()) (extra k) _

theorem posted_success (x : Fock.Space) (o : Reports R h k) :
    let z := planted R n q d y h β r t l v k g f x
    (⟪z,mask (legend R h k) (some o) z⟫_ℂ).re = success (Step k) (extra k) *
        Trigger.weight R n q d y h β r t l v k g f x o := by
  refine (direct_success (program R n q d y h β r t l v k g f)
    (circuit R n q d y h β r t l v k g f) (.inr ()) (extra k) (R.live h β (g 0) x) o).trans ?_
  rw [Trigger.weight,Successive.born,←finalBank_at]
  rfl

theorem posted_busy (x : Fock.Space) :
    let z := planted R n q d y h β r t l v k g f x
    (⟪z,mask (legend R h k) none z⟫_ℂ).re = busy (Step k) (extra k) * ‖x‖^2 := by
  refine (direct_busy (program R n q d y h β r t l v k g f)
    (circuit R n q d y h β r t l v k g f) (.inr ()) (extra k)
    (Successive.seat R h β (g 0) x)).trans ?_
  rw [LinearIsometry.norm_map]

theorem busy_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, busy (Step (ticks R h)) (extra (ticks R h)) < ε := by
  have ht : Tendsto (fun h : ℝ => 1 / ((ticks R h : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun h => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) :
        (fun h => (ticks R h : ℝ)) ≤ (fun h => (ticks R h : ℝ) + 1))
      (tendsto_natCast_atTop_atTop.comp (ticks_large R)))
  exact (ht.eventually (gt_mem_nhds he)).mono fun h hh => lt_of_le_of_lt (busy_bound _) hh

#print axioms planted_zero
#print axioms posted_success
#print axioms posted_busy
#print axioms busy_small

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
