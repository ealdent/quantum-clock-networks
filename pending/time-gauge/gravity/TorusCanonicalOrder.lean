import TorusCanonicalOneRisk

/-! # The measurement schedule is independent of the reading and confidence level -/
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

variable (L : ArrayClock p b s c a)

/-- The number of interventions, particle cutoff and auxiliary apparatus
may all grow on one schedule. These requirements do not use a time, a
frame or the desired accuracy. -/
structure Run (P : Apparatus ρ w D) (L : ArrayClock p b s c a) where
  cutoff : ℝ → ℕ
  steps : ℝ → ℕ
  grows : Tendsto steps (𝓝[>] (0:ℝ)) atTop
  order : ∀ᶠ h : ℝ in 𝓝[>] 0, steps h ≤ cutoff h ∧ cutoff h ≤ P.level h
  resolves : ∀ᶠ h : ℝ in 𝓝[>] 0, L.Resolved P h (cutoff h) (steps h)

theorem ArrayClock.resolve_at (hc : c ≠ 0) (n : ℕ) :
    ∃ k ≥ n, ∀ᶠ h : ℝ in 𝓝[>] 0, L.Resolved P h k n := by
  have ha := P.measurement.fire_limit p b |L.strike n| hc (Set.finite_range L.site).isCompact
    (isCompact_singleton (x := L.scan.beam (displacement n)))
    (one_div_pos.mpr (displacement_pos n))
  obtain ⟨k,hk,hh⟩ := ((eventually_ge_atTop n).and ha).exists
  refine ⟨k,hk,?_⟩
  filter_upwards [hh] with h hg β hb t i
  exact hg β hb _ rfl t _ ⟨i,rfl⟩ _ le_rfl

theorem run_exists (hc : c ≠ 0) : Nonempty (Run P L) := by
  choose k hk hh using L.resolve_at P hc
  have hs (n : ℕ) : ∀ᶠ h : ℝ in 𝓝[>] 0, k n ≤ P.level h ∧ L.Resolved P h (k n) n :=
    (P.schedule.grows.eventually (eventually_ge_atTop (k n))).and (hh n)
  obtain ⟨n,hn,ho⟩ := Pair.Sequence.diagonal _ hs
  exact ⟨k ∘ n,n,hn,ho.mono (fun h h₁ => ⟨hk (n h),h₁.1⟩),ho.mono (fun _ h₁ => h₁.2)⟩

variable {L P} (R : Run P L)

theorem Run.cutoff_limit : Tendsto R.cutoff (𝓝[>] (0:ℝ)) atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [R.grows.eventually (eventually_ge_atTop n),R.order] with h hn hh
  exact hn.trans hh.1

theorem Run.fine (he : 0 < ε) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a,
      L.chance P h (R.cutoff h) β t (fun x : Record Chip (R.steps h) => L.bad ε t x) < q := by
  filter_upwards [R.resolves,R.grows.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp R.grows).eventually (eventually_gt_atTop (L.expense ε / q))]
    with h hh hn hq' β hb t
  refine (L.bound P hh hb t hn he).trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
  rwa [mul_comm,← div_lt_iff₀ hq]

#print axioms ArrayClock.resolve_at
#print axioms run_exists
#print axioms Run.cutoff_limit
#print axioms Run.fine

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
