import TorusCanonicalModeInjection

/-! # Control of every event including tails of the displayed time -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {J : Reserve E} {D : Layout J} {u₀ : Atlas s c}
  {w : Window u₀ a} {ρ : TorusQuantum.Width} {P : Apparatus ρ w D}
  {β : ScaleTT.Frame} {L : ArrayClock p b s c a}
  {G : Geometry L.scan q radius} (R : Protocol P L (family G.line))


open AntiWick.Infinite (AllMode AllOcc neutral End)
open TorusAtlas.Clip.Boundary (particles particles_dense)
open Pair.Sample (ev IsPOVM)
open scoped Classical
variable {B : Device} {u : ℂ × ℂ} {h : ℝ}

theorem event_difference (hu : u ∈ amplitudes) (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1)
    (t : Reading a) (hn : 0 < R.steps h) (hm : R.steps h ≤ R.size h)
    (V : Finset (Fin (R.outcomes h))) (β : ScaleTT.Frame) :
    |ev (clockU (atPlanck β h) ρ w t.val (prepare R u h)) (∑ i ∈ V, R.effects B h i) -
      ev (clockU (atPlanck β h) ρ w t.val (R.prep (state G.line u) h))
        (∑ i ∈ V, R.effects B h i)| ≤ 4 / (R.steps h:ℝ) := by
  let W := clockU (atPlanck β h) ρ w t.val
  let y := W (prepare R u h)
  let x := W (R.prep (state G.line u) h)
  have hx : ‖x‖ = 1 := by
    unfold x
    rw [W.norm_map,Protocol.prep,R.input_norm]
    exact family_unit G.line ⟨u,hu,rfl⟩
  have hy : ‖y‖ = 1 := (W.norm_map _).trans (normalized R hu h)
  rw [map_sum,map_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ V).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ V) (fun _ _ _ => abs_nonneg _)).trans
      ((Cascade.povm_distance (R.valid hs hb h) hy hx).trans ?_))
  unfold x y
  rw [norm_sub_rev,← map_sub,W.norm_map]
  refine (mul_le_mul_of_nonneg_left (close R hu h) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc,show (2:ℝ)*2=4 by norm_num]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    ((Nat.cast_le.mpr hm).trans (le_add_of_nonneg_right zero_le_one))

theorem tail (hm : Pair.Matched s β) (hu : u ∈ amplitudes)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Quotient.TailAt β ρ w (prepare R u) (R.effects B) R.display h
      (R.steps h) ((20 * L.gain)^2) 24 := by
  have hx : state G.line u ∈ family G.line := ⟨u,hu,rfl⟩
  filter_upwards [R.tail hm hx (family_unit G.line hx) hs hb,R.order,
    R.grows.eventually (eventually_gt_atTop 0)] with h ht ho hn t ε he
  have hf := (abs_le.mp (event_difference R hu hs hb t hn ho.1
    (Finset.univ.filter (fun i => ε ≤ |t.val - R.display h i|)) β)).2
  rw [show (24:ℝ)/R.steps h = 20/R.steps h + 4/R.steps h by ring]
  linarith only [hf,ht t ε he]

#print axioms event_difference
#print axioms tail

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
