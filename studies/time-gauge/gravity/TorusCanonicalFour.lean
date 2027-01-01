import TorusCanonicalDemodulate

/-! # Four expectations in a single prepared state -/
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

open Fock (embed ground)
variable (S : Scan p b)

def Scan.gain :=
  max (3/|S.first.coupling|) (3/|S.second.coupling|)

theorem Scan.gain_pos : 0 < S.gain :=
  lt_of_lt_of_le (div_pos (by norm_num) (abs_pos.mpr S.first.coupling_ne)) (le_max_left _ _)

theorem Scan.combine_bound {x y : Fin 4 → ℝ} (h : ∀ i, |x i-y i| ≤ ε) :
    dist (S.combine x) (S.combine y) ≤ S.gain * ε := by
  have he := (abs_nonneg _).trans (h 0)
  have ha (i j : Fin 4) : |(x i+x j)-(y i+y j)| ≤ 2*ε := by
    rw [add_sub_add_comm,two_mul]
    exact (abs_add_le _ _).trans (add_le_add (h i) (h j))
  have hs (i j : Fin 4) : |(x i-x j)-(y i-y j)| ≤ 2*ε := by
    rw [sub_sub_sub_comm,two_mul]
    exact (abs_sub _ _).trans (add_le_add (h i) (h j))
  rw [Scan.combine,Scan.combine,Prod.dist_eq,Scan.gain]
  exact max_le ((recover_le (ha 0 1) (ha 2 3)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) he))
    ((recover_le (hs 0 1) (hs 2 3)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) he))

variable (M : Measurement s c a)

def Scan.actual (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (i : Fin 4) :=
  (⟪M.state h S.input,M.probe 2 p b (S.site i) h β t (M.state h S.input)⟫_ℂ).re

/-- The fixed common state and four positions work uniformly over the
whole window. -/
theorem Scan.actual_limit (hc : c ≠ 0) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a,
      ∀ i, |S.actual M h β t i - S.mean (S.site i) (epoch s c t)| < ε := by
  let B : Fin 4 → Device := fun i => Fock.Bounded.meter 2 p b 0 (S.site i)
  have hb (i) : ‖B i‖ ≤ Fock.Bounded.meterBound 2 p b := Fock.Bounded.meter_uniform ..
  filter_upwards [M.limit hb (fun _ => continuous_of_discreteTopology)
    (isCompact_singleton (x := Measurement.align s c S.input)) he]
    with h hh β hm t i
  have h₁ := hh β hm _ (mem_singleton _) t i
  unfold B at h₁
  rw [Measurement.aligned_meter _ _ _ s t hc] at h₁
  rw [Scan.actual,Scan.mean,← (M.state h).inner_map_map S.input
    (Fock.Bounded.meter 2 p b (epoch s c t) (S.site i) S.input),
    ←Complex.sub_re,←inner_sub_right]
  refine (Complex.abs_re_le_norm _).trans_lt ((norm_inner_le_norm _ _).trans_lt ?_)
  rw [LinearIsometry.norm_map,S.unit,one_mul]
  exact h₁

#print axioms Scan.gain_pos
#print axioms Scan.combine_bound
#print axioms Scan.actual_limit

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
