import TorusCanonicalAdaptive

/-! # Finite errors for the signal and the displayed time -/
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

open Fock.Pulse (U U_norm U_zero localUnitary)
open Apparatus (mean)
variable (L : ArrayClock p b s c a) {x : Fock.Space} {B : Device}

variable {P L} (R : Protocol P L K)

theorem Protocol.loss_bound (h : ℝ) (hn : 0 < R.steps h) :
    R.loss h ≤ 41 / R.steps h := by
  have hp : (0:ℝ) < R.steps h := by exact_mod_cast hn
  unfold Protocol.loss displacement
  field_simp
  nlinarith

theorem Protocol.risk_bound {h : ℝ}
    (hs : L.Steady P K h (R.cutoff h) (R.size h) (R.steps h))
    {β : ScaleTT.Frame} (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (t : Reading a) (hn : 0 < R.steps h) (he : 0 < ε) :
    ev (R.live h β t x)
      (Cascade.event (R.kraus h) (fun r : R.Tape h => L.bad ε t r)) ≤
      (20 * L.gain)^2 / ((R.steps h:ℝ) * ε^2) + 20 / R.steps h := by
  have hp : (0:ℝ) < R.steps h := by exact_mod_cast hn
  have hy := (R.live_norm h β t x).trans hx1
  have hd := div_pos (by norm_num : (0:ℝ)<2) (displacement_pos (R.steps h))
  have hm' := Cascade.event_bound (R.complete h) hy (amp_prob (L.expectation t)) hd.le
    (hs β hm x hx t) (fun r : R.Tape h => L.bad ε t r)
  rw [show (Fintype.card Chip:ℝ) = 10 by simp [Chip]] at hm'
  refine (sub_le_iff_le_add'.mp ((le_abs_self _).trans hm')).trans (add_le_add ?_ ?_)
  · refine (L.ideal_risk he t hn).trans_eq ?_
    unfold ArrayClock.margin
    have hg := L.good
    field_simp
  · unfold displacement
    field_simp
    linarith

theorem Protocol.flag_bound {h : ℝ}
    (hs : L.Steady P K h (R.cutoff h) (R.size h) (R.steps h))
    (hg : L.Clear P K h (R.size h) (R.steps h))
    {β : ScaleTT.Frame} (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (t : Reading a) (hn : 0 < R.steps h) (hb : ‖B‖ ≤ 1) (hi : L.scan.Blind B) :
    |∑ r : R.Tape h, ev (Cascade.W (R.kraus h) r (R.live h β t x)) (testBit P h B 0) -
      prediction s c x B t| ≤ 41 / R.steps h := by
  have m := R.adaptive_bound hs hm hx hx1 t (fun _ => testBit P h B 0)
    (fun _ => prediction s c x B t) (fun _ => yes_bound ((P.fixed_norm h B).trans hb))
    (fun _ => by
      rw [test_probability P h B ((R.live_norm h β t x).trans hx1),prediction,← mul_sub,
        add_sub_add_left_eq_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (1/2:ℝ) ≤ 1)).trans
        (hg β hm x hx hx1 t _ hb hi).le)
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans m
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,R.law_total,one_mul] at hh
  exact hh.trans (R.loss_bound h hn)

#print axioms Protocol.loss_bound
#print axioms Protocol.risk_bound
#print axioms Protocol.flag_bound

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
