import SliceRestartSecant

/-! # Commutators for every pair and bounds on arbitrary surrogate readings -/
noncomputable section
namespace ADM.Slice.Restart
open Quantum Filter Set
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick (turn Invariant)
open AntiWick.Infinite (neutral AllMode End embed vacuum vacuum_unit)
open AntiWick.Infinite.Packet (Labels Localized vacuum_localized)
open LatticeCharge (Site)
open TorusQuantum (Mode)
open Motion (Launch WaveBounds label)
open Motion.Readout (meter speed speed_pos)
open Osgood (Detector Probe BddTwo expect expect_centered expect_le atPlanck atPlanck_pos
  atPlanck_width atPlanck_limit unitFrame classicalRate fullBracket classicalRate_bound
  fullBracket_joint physical_bracket shearDetector_lifts shearProbe_smooth shearX)
open Sharp.Free (path)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000
variable {s c a T p ε η δ h r t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {j : Fin 5} {γ : ℝ → TorusAtlas.State} {α : Labels} {ψ : ℝ → ↥neutral}
open Kick (future contrast pulse rate)
open TorusUnitary (Path)

/-- Transporting the comparison operator back to the start r costs no operator norm. -/
private theorem transport_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : Path E) (h r t : ℝ) (Y B : E →L[ℂ] E) :
    ‖Y * atSlice A h r 0 B - atSlice A h r 0 B * Y‖ =
      ‖view A h Y r * B - B * view A h Y r‖ ∧
    ‖atSlice A h r 0 B - atSlice A h r t Y‖ = ‖B - view A h Y t‖ := by
  constructor
  · rw [← view_norm A h _ r,view_sub,view_mul,view_mul,view_atSlice,view_zero]
  · rw [← view_norm A h _ r,view_sub,view_atSlice,view_atSlice,view_zero]

theorem contrast_error (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ)
    (B R : End) :
    |contrast a ρ j h p R| ≤ |contrast a ρ j h p B| + 2 * ‖B-R‖ := by
  have hs := expect_le ((Kick.pulse_norm a ρ j h p vacuum).trans vacuum_unit).le
    (le_refl ‖B-R‖)
  have hv := expect_le vacuum_unit.le (le_refl ‖B-R‖)
  have hd : |contrast a ρ j h p B - contrast a ρ j h p R| ≤ 2 * ‖B-R‖ := by
    rw [contrast,contrast,sub_sub_sub_comm,two_mul]
    exact (abs_sub _ _).trans (add_le_add hs hv)
  have he := abs_sub_abs_le_abs_sub (contrast a ρ j h p R) (contrast a ρ j h p B)
  rw [abs_sub_comm (contrast a ρ j h p R)] at he
  linarith only [he,hd]

/-- Any proposed operator at t must either fail to commute with the reading at r
    or incur the stated operator-norm error. No norm cap on B is imposed. -/
theorem robust (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < 2 * speed u a j p) :
    Near (fun h r t => ∀ B : End,
      let A := future β ρ w j h r
      L * |t-r| ≤ a*|p|/h * ‖A*B-B*A‖ + 2 * ‖B-future β ρ w j h t‖) := by
  refine ((response_floor q w hb β ρ hL).and
    (Near.planck (q:=fun h => 0 < h) self_mem_nhdsWithin)).mono ?_
  rintro h r t ⟨he,hh⟩ B
  let A := path β ρ w h
  let Y := meter a ρ j h
  let R := atSlice A h r t Y
  let S := atSlice A h r 0 B
  have hs := (contrast_error a ρ j h p S R).trans
    (add_le_add (Kick.contrast_bound w.pos ρ j hh p S) le_rfl)
  have ht := transport_pair A h r t Y B
  unfold S R at hs
  rw [ht.1,ht.2] at hs
  exact he.trans hs

theorem pairs (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < 2 * speed u a j p) :
    Near (fun h r t =>
      let A := future β ρ w j h r
      let B := future β ρ w j h t
      L * |t-r| * h ≤ (a*|p|) * ‖A*B-B*A‖) := by
  refine ((response_floor q w hb β ρ hL).and
    (Near.planck (q:=fun h => 0 < h) self_mem_nhdsWithin)).mono ?_
  rintro h r t ⟨he,hh⟩
  have hs := he.trans (Kick.contrast_bound w.pos ρ j hh p
    (atSlice (path β ρ w h) h r t (meter a ρ j h)))
  rw [atSlice_bracket,div_mul_eq_mul_div,le_div_iff₀ hh] at hs
  exact hs

theorem commuting (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < 2 * speed u a j p) :
    Near (fun h r t => ∀ B : End, Commute (future β ρ w j h r) B →
      L * |t-r| ≤ 2 * ‖B-future β ρ w j h t‖) := by
  refine (robust q w hb β ρ hL).mono fun h r t he B hB => ?_
  specialize he B
  dsimp only at he
  rwa [hB.eq,sub_self,@norm_zero End _,mul_zero,zero_add] at he

#print axioms robust
#print axioms pairs
#print axioms commuting
end ADM.Slice.Restart
