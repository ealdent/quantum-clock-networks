import TorusCanonicalProtocolPOVM

/-! # The two marginals and their errors at a finite regulator -/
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

theorem Protocol.display_event (h : ℝ) (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1)
    (t : Reading a) (ε : ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i => ε ≤ |t.val - R.display h i|), R.effects B h i) =
      Cascade.event (R.kraus h) (fun r : R.Tape h => L.bad ε t r) := by
  refine (R.coarse h (fun _ => B) (fun q => L.bad ε t q.1)).trans ?_
  rw [Cascade.event,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hp : L.bad ε t r
  · simp only [hp,if_true]
    exact Cascade.joint_marginal (R.kraus h) (F:=fun _ : R.Tape h => testBit P h B)
      (fun _ => test_povm P h hs hb) r
  simp only [hp,if_false,Finset.sum_const_zero]

theorem Protocol.flag_event (h : ℝ) (B : Device) (y : ↥neutral) :
    ev y (∑ i ∈ Finset.univ.filter (R.keep h), R.effects B h i) =
      ∑ r : R.Tape h, ev (Cascade.W (R.kraus h) r y) (testBit P h B 0) := by
  have hc := R.coarse h (fun _ => B) (fun q => q.2 = 0)
  refine (congrArg (ev y) hc).trans ?_
  simp only [Fin.sum_univ_two,if_true,if_neg (by decide : (1:Fin 2) ≠ 0),add_zero,
    map_sum,Cascade.joint_born]

theorem Protocol.bad_finite {h : ℝ}
    (ht : L.Steady P K h (R.cutoff h) (R.size h) (R.steps h))
    {β : ScaleTT.Frame} (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) (t : Reading a)
    (hn : 0 < R.steps h) (he : 0 < ε) :
    ev (clockU (atPlanck β h) ρ w t.val (R.prep x h))
      (∑ i ∈ Finset.univ.filter (fun i => ε ≤ |t.val - R.display h i|), R.effects B h i) ≤
      (20 * L.gain)^2 / ((R.steps h:ℝ) * ε^2) + 20 / R.steps h := by
  rw [R.display_event h hs hb]
  exact R.risk_bound ht hm hx hx1 t hn he

theorem Protocol.flag_finite {h : ℝ}
    (ht : L.Steady P K h (R.cutoff h) (R.size h) (R.steps h))
    (hg : L.Clear P K h (R.size h) (R.steps h))
    {β : ScaleTT.Frame} (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (hb : ‖B‖ ≤ 1) (hi : L.scan.Blind B) (t : Reading a) (hn : 0 < R.steps h) :
    |ev (clockU (atPlanck β h) ρ w t.val (R.prep x h))
      (∑ i ∈ Finset.univ.filter (R.keep h), R.effects B h i) - prediction s c x B t| ≤
      41 / R.steps h := by
  rw [R.flag_event]
  exact R.flag_bound ht hg hm hx hx1 t hn hb hi

#print axioms Protocol.display_event
#print axioms Protocol.flag_event
#print axioms Protocol.bad_finite
#print axioms Protocol.flag_finite

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
