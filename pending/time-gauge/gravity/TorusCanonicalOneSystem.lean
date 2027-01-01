import TorusCanonicalReuse
import TorusAtlasSolve
import SliceWeylSix
import SliceWeylSmear

/-! # A clock with a finite neutral launch in a vacuum universe -/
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

def FinitePrep.Reusable : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
    ∀ t : Reading a, ∀ (m : Record Chip (R.steps h) → ℕ)
      (F : (r : Record Chip (R.steps h)) → Fin (m r) → End), (∀ r, IsPOVM (F r)) →
      V.reuse R h β t F < ε

theorem FinitePrep.reusable : V.Reusable R := by
  intro e he
  filter_upwards [V.gentle R,R.grows.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp R.grows).eventually
      (eventually_gt_atTop ((20 * L.noise + 4) / e))] with h hh hn h' β hb t m F hF
  refine (hh β hb t m F hF).trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
  rwa [mul_comm e,← div_lt_iff₀ he]

/-- Five positions of one curvature component, one neutral preparation,
one sequence, no time query. All matched frames share the same instruments,
the same input and the same decoder at the same parameter h. -/
theorem one_system (s : ℝ) (hc : c ≠ 0) (ρ : TorusQuantum.Width)
    (p : Profile δ) (b : Slot) (hr : 0 < radius) (cost : AllOcc → ℝ) (price : Price) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a) (D : Layout Fock.six)
      (L : ArrayClock p b s c a) (V : FinitePrep D L cost)
      (P : Apparatus ρ w D) (R : Run P L),
      0 < a ∧ (∀ i, ‖L.site i‖ < radius) ∧
      (∀ h, V.start R h ∈ particles ∧ ‖V.start R h‖ = 1 ∧ IsPOVM (R.effects h)) ∧
      V.Slow R price ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∀ μ, (V.start R h).val μ ≠ 0 → |h * cost μ| < ε) ∧
      V.Reusable R ∧ Pair.Matched s (Pair.frame s) ∧
      ∀ β : ScaleTT.Frame, Pair.Matched s β →
        Quotient.Relational β ρ w (V.start R) R.effects R.report := by
  obtain ⟨u⟩ := TorusAtlas.atlas_exists s hc
  obtain ⟨a,w⟩ := TorusAtlas.Clip.window_exists u
  obtain ⟨D⟩ := layout_exists Fock.six
  obtain ⟨L,hl⟩ := array_exists p b s hc w.pos.le hr
  obtain ⟨V,P,R,hg⟩ := controlled ρ w D L hc cost price
  exact ⟨u,a,w,D,L,V,P,R,w.pos,hl,fun h => ⟨V.sparse R h,V.unit R h,R.normalized h⟩,
    hg,fun _ he => hg.small he,V.reusable R,fun _ => rfl,fun _ hb => V.relational R hb⟩

#print axioms FinitePrep.reusable
#print axioms one_system

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
