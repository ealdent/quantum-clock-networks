import TorusCanonicalFinitePrep

/-! # Transfer of the complete calibration under norm perturbations -/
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

open Pair.Sample (Positive ev_one ev_eq)

theorem translation_bound (x y : ↥neutral) {M : End} (hM : Positive M) :
    ev y M ≤ 2 * ev x M + 2 * ev (x-y) M := by
  have h := hM (x+(x-y))
  simp only [ev_eq,map_add,map_sub,inner_sub_left,inner_add_left,inner_add_right,inner_sub_right,
    Complex.add_re,Complex.sub_re] at h ⊢
  linarith only [h]

theorem event_bound {F : Fin n → End} (hF : IsPOVM F) (V : Finset (Fin n)) (x y : ↥neutral) :
    ev y (∑ j ∈ V, F j) ≤ 2 * ev x (∑ j ∈ V, F j) + 2 * ‖x-y‖^2 := by
  have h : Positive (∑ j ∈ V, F j) := by
    intro z
    rw [map_sum]
    exact Finset.sum_nonneg fun i _ => hF.positive i z
  refine (translation_bound x y h).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  rw [← ev_one,← hF.total,map_sum,map_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V) fun i _ _ => hF.positive i _

variable {P} {L : ArrayClock p b s c a} (R : Run P L)

theorem Run.stable {v : ℝ → ↥neutral}
    (hv : Tendsto (fun h => ‖R.start h - v h‖) (𝓝[>] (0:ℝ)) (𝓝 0))
    {β : ScaleTT.Frame} (hb : Pair.Matched s β) :
    Quotient.Calibrated β ρ w v R.effects R.report := by
  intro ε he q hq
  have hh : Tendsto (fun h => ‖R.start h - v h‖ ^ 2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using hv.pow 2
  have hd : 0 < q/4 := by positivity
  filter_upwards [R.calibrated hb ε he _ hd,hh.eventually (gt_mem_nhds hd)] with h hp hl t
  refine (event_bound (R.normalized h) _
    (clockU (atPlanck β h) ρ w t.val (R.start h)) _).trans_lt ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  linarith only [hp t,hl]

#print axioms translation_bound
#print axioms event_bound
#print axioms Run.stable

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
