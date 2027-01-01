import TorusCanonicalSuccessiveBase
/-! # The fixed two-port instrument and the compact set of changed inputs -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Successive
open Filter Set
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
set_option maxHeartbeats 1600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}

/-- The two kicks in a single slice are both actual fixed detectors. -/
def rotor (P : Apparatus ρ w D) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h l : ℝ) : End :=
  (P.fixedKick n q d 0 h l).val * (P.fixedKick n q d y h (-l)).val

theorem rotor_unitary (P : Apparatus ρ w D) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h l : ℝ) : rotor P n q d y h l ∈ unitary End :=
  (unitary End).mul_mem (P.fixedKick_unitary ..) (P.fixedKick_unitary ..)

/-- The reference instrument has exactly two state changes, including amplitudes. -/
def act (q : Profile σ) (d : Slot) (y : X) (s c : ℝ) (r : Reading a) (l : ℝ) :=
  fork (pairKick q d y l (epoch s c r))

theorem act_complete (q : Profile σ) (d : Slot) (y : X) (s c : ℝ) (r : Reading a) (l : ℝ) :
    Complete (act q d y s c r l) :=
  fork_complete (Spectrum.Spectator.kick_unitary ..)

def Reaches (q : Profile σ) (d : Slot) (y : X) (s c a C : ℝ) (K Y : Set Fock.Space) :=
  K ⊆ Y ∧ ∀ x ∈ K, ∀ r : Reading a, ∀ l, |l| ≤ C → ∀ i, act q d y s c r l i x ∈ Y

theorem reaches (q : Profile σ) (d : Slot) (y : X) (s c a C : ℝ) (hK : IsCompact K) :
    ∃ Y, IsCompact Y ∧ Reaches q d y s c a C K Y := by
  obtain ⟨_,hX,hx⟩ := Measurement.free_step q d s c a C (isCompact_singleton (x:=y)) hK
  obtain ⟨_,hZ,hz⟩ := Measurement.free_step q d s c a C (isCompact_singleton (x:=(0:X))) hX
  let f (p : Fock.Space × Fock.Space) := (1/2:ℂ) • (p.1 + p.2)
  let g (p : Fock.Space × Fock.Space) := (1/2:ℂ) • (p.1 - p.2)
  have hf := (hK.prod hZ).image (show Continuous f from by unfold f;fun_prop)
  have hg := (hK.prod hZ).image (show Continuous g from by unfold g;fun_prop)
  refine ⟨_,hK.union (hf.union hg),subset_union_left,fun x hx₀ r l hl i => Or.inr ?_⟩
  have hh := hz _ (hx x hx₀ r y rfl (-l) (by rwa [abs_neg])) r 0 rfl l hl
  fin_cases i
  · change act q d y s c r l 0 x ∈ _
    rw [act,fork_plus]
    exact Or.inl ⟨(x,_),⟨hx₀,hh⟩,rfl⟩
  change act q d y s c r l 1 x ∈ _
  rw [act,fork_minus]
  exact Or.inr ⟨(x,_),⟨hx₀,hh⟩,rfl⟩

/-- The isometry into the actual evolved preparation. -/
def seat (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (r : Reading a) :
    Fock.Space →ₗᵢ[ℂ] ↥neutral :=
  (clockU (atPlanck β h) ρ w r.val).toLinearIsometry.comp (R.input h)

theorem seat_eq (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (r : Reading a)
    (x : Fock.Space) : seat R h β r x = R.live h β r x := rfl

/-- No adjoint propagation is applied between measurements. -/
def move (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ) (β : ScaleTT.Frame)
    (r t : Reading a) : End :=
  (Causal.travel ρ w h β r t).toContinuousLinearEquiv.toContinuousLinearMap

theorem move_norm (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ) (β : ScaleTT.Frame)
    (r t : Reading a) (x : ↥neutral) : ‖move ρ w h β r t x‖ = ‖x‖ :=
  (Causal.travel ρ w h β r t).norm_map _

theorem move_seat (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a)
    (x : Fock.Space) : move ρ w h β r t (seat R h β r x) = seat R h β t x := by
  change Causal.travel ρ w h β r t (clockU (atPlanck β h) ρ w r.val (R.input h x)) = _
  rw [← Causal.travel_eq,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
  rfl

#print axioms rotor_unitary
#print axioms act_complete
#print axioms reaches
#print axioms seat_eq
#print axioms move_norm
#print axioms move_seat

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
