import TorusCanonicalStablePrep
import TorusCanonicalBeamEnergy

/-! # A finite preparation with control of the whole occupation support -/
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
open scoped BigOperators Classical
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {N count : ℝ → ℕ} {n : ℕ} {radius : ℝ}

open TorusAtlas.Clip.Boundary (particles)
variable {P} {L : ArrayClock p b s c a} {cost : AllOcc → ℝ}
variable (V : FinitePrep D L cost) (R : Run P L)

def FinitePrep.start (h : ℝ) : ↥neutral := V.v (P.level h) (R.steps h)

theorem FinitePrep.unit (h : ℝ) : ‖V.start R h‖ = 1 := V.norm _ _

theorem FinitePrep.sparse (h : ℝ) : V.start R h ∈ particles := V.finite _ _

theorem FinitePrep.distance (h : ℝ) :
    ‖R.start h - V.start R h‖ < 1 / ((R.steps h:ℝ)+1) :=
  V.near (P.level h) (R.steps h)

theorem FinitePrep.close :
    Tendsto (fun h => ‖R.start h - V.start R h‖) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  squeeze_zero (fun _ => norm_nonneg _) (fun h => (V.distance R h).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp R.grows)

theorem FinitePrep.relational {β : ScaleTT.Frame} (hb : Pair.Matched s β) :
    Quotient.Relational β ρ w (V.start R) R.effects R.report :=
  Quotient.relational β ρ w (fun h _ => R.normalized h) (fun h _ => V.unit R h)
    (R.stable (V.close R) hb)

def FinitePrep.invoice (price : Price) : Price :=
  fun i j k l n => |price i j k l n| + |V.cap i n| + displacement n ^ 2

variable {price : Price}

def FinitePrep.Slow (price : Price) :=
  Tendsto (fun h => h * R.charge (V.invoice price) h) (𝓝[>] (0:ℝ)) (𝓝 0)

theorem FinitePrep.Slow.small {V : FinitePrep D L cost} {R : Run P L}
    (hs : V.Slow R price) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ μ, (V.start R h).val μ ≠ 0 → |h * cost μ| < ε := by
  filter_upwards [Metric.tendsto_nhds.mp hs ε he] with h hh μ hm
  rw [Real.dist_eq,sub_zero,abs_mul] at hh
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)).trans_lt hh
  refine le_trans (V.controls (P.level h) (R.steps h) μ hm) ((le_abs_self _).trans ?_)
  unfold Run.charge FinitePrep.invoice
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_abs_self _))

#print axioms FinitePrep.unit
#print axioms FinitePrep.sparse
#print axioms FinitePrep.distance
#print axioms FinitePrep.close
#print axioms FinitePrep.relational
#print axioms FinitePrep.Slow.small

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
