import TorusCanonicalFringes

/-! # Five fixed pulses give a repeatable ten-outcome instrument -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase phase_norm phase_add angle)
open Smear (Profile)
open Scalar (omega)
open HJ.Flow (hubble)
open Measurement (epoch epoch_gap)
open scoped Real
namespace Spectrum
variable {δ r t d : ℝ} {b : Slot} {p : Profile δ} {m : Fock.Mode}

open Pair.Sample (ev IsPOVM)
open Trials (Record empirical risk weight)
open scoped BigOperators
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable (S : Scan p b) {B : Fin 5 → End} {n : ℕ}

theorem sampler_supported (hs : ∀ i, Supported A (B i)) (x : Chip) :
    Supported A (sampler B x) :=
  ((unit_supported A).add ((hs _).scale _)).scale _

theorem sampler_star (hs : ∀ i, Supported A (star (B i))) (x : Chip) :
    Supported A (star (sampler B x)) := by
  rw [sampler,star_smul,star_add (1:End) (tilt x.2 • B x.1),star_one,star_smul]
  exact ((unit_supported A).add ((hs _).scale _)).scale _

theorem sampler_approx (B : Fin 5 → End) (f : Fin 5 → ℝ) (v : ↥neutral) (x : Chip) :
    ‖sampler B x v - amplitude f x • v‖ ≤ ‖B x.1 v - phase (f x.1) • v‖ := by
  have he : sampler B x v - amplitude f x • v =
      normal • tilt x.2 • (B x.1 v - phase (f x.1) • v) := by
    rw [sampler,amplitude,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
      mul_smul,add_smul,one_smul,mul_smul,← smul_sub,add_sub_add_left_eq_sub]
    simp only [smul_sub]
  rw [he,norm_smul,norm_smul,tilt_norm,one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) normal_le

variable (p : Profile δ) (b : Slot) (y : Fin 5 → X)

def station (N : ℕ) (h l : ℝ) (i : Fin 5) : End :=
  (P.fixedKick N p b (y i) h l).val

def step (N : ℕ) (h l : ℝ) := sampler (station P p b y N h l)

theorem step_complete (N : ℕ) (h l : ℝ) :
    ∑ x, star (step P p b y N h l x) * step P p b y N h l x = 1 :=
  sampler_full (B := station P p b y N h l) (fun _ => P.fixedKick_unitary ..)

theorem step_support (N : ℕ) (h l : ℝ) (x : Chip) :
    Supported (D.sites (P.level h) ∪ Pair.band (P.band h)) (step P p b y N h l x) :=
  sampler_supported (B := station P p b y N h l) (fun _ => P.fixedKick_support ..) x

theorem step_star (N : ℕ) (h l : ℝ) (x : Chip) :
    Supported (D.sites (P.level h) ∪ Pair.band (P.band h)) (star (step P p b y N h l x)) :=
  sampler_star (B := station P p b y N h l) (fun i =>
    Kick.supported_star (P.fixed_support h _) (P.fixed_meter_sa N p b (y i) h) l) x

#print axioms sampler_supported
#print axioms sampler_star
#print axioms sampler_approx
#print axioms step_complete
#print axioms step_support
#print axioms step_star

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
