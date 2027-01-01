import SlicePulseRateSecant

/-! # One small-h threshold, all time intervals, and a fixed reference operator -/
noncomputable section
namespace ADM.Slice.Kick
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open Quantum Quantum.Sharp
open ADM.Gowdy.Weyl (phase phase_norm phase_add phase_cont)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End neutral vacuum)
open Motion.Readout (meter detector hermitian contraction)
variable {a h r p : ℝ} {j : Fin 5} {ρ : TorusQuantum.Width}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (Launch WaveBounds)
open Motion.Readout (pointer speed speed_pos)
open AntiWick.Infinite (vacuum_unit)
open AntiWick.Infinite.Packet (vacuum_localized)
open Sharp.Free (path U_eq_packet)
open Osgood (expect UniformZero)
variable {s c T ε δ t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}

open Osgood (Barrier Track fullBracket unitFrame shearX fullBracket_joint
  shearProbe_smooth shearDetector_lifts expect_centered)
variable {β : ScaleTT.Frame} {w : Window u a} {L : ℝ}


/-- Exact cancellation at the origin, with no limit in h. -/
theorem contrast_zero (ha : 0 < a) (ρ : TorusQuantum.Width) (j : Fin 5)
    (hh : 0 < h) (p : ℝ) :
    contrast a ρ j h p (meter a ρ j h) = 0 := by
  rw [contrast,expect,expect,invisible ha ρ j hh p (Commute.refl _),sub_self]

/-- The signed derivative is bounded below everywhere including the endpoints. -/
theorem rate_floor (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      L ≤ contrast a ρ j h p (rate β ρ w j h t) := by
  filter_upwards [rate_limit q w hb β ρ _ (sub_pos.mpr hL)] with h he t ht
  linarith only [(abs_lt.mp (he t ht)).1,pointer_forward q w.pos ht]

/-- Secants with positive orientation, uniformly down to infinitesimal separations. -/
theorem increase (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t : ℝ, |r| ≤ T → |t| ≤ T → r ≤ t →
      let C := fun z => contrast a ρ j h p (future β ρ w j h z)
      L * (t-r) ≤ C t - C r := by
  filter_upwards [secant_limit q w hb β ρ (sub_pos.mpr hL)] with h he r t hr ht hrt
  have hc := (abs_le.mp (he r t hr ht)).1
  rw [abs_of_nonneg (sub_nonneg.mpr hrt)] at hc
  have hl := mul_le_mul_of_nonneg_left
    (q.clock.bounds (q.inside hr) (q.inside ht) hrt).1 (inv_pos.mpr w.pos).le
  dsimp only at hc ⊢
  unfold speed pointer at hc
  linarith only [hc,hl]

/-- The initial meter fails to commute with every nontrivial increment.
No assertion of a commutator between two arbitrary later times is needed. -/
theorem intervals (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t : ℝ, |r| ≤ T → |t| ≤ T →
      let Y := meter a ρ j h
      let B := future β ρ w j h t - future β ρ w j h r
      L * |t-r| ≤ |contrast a ρ j h p B| ∧
      |contrast a ρ j h p B| ≤ a*|p|/h * ‖Y*B-B*Y‖ := by
  filter_upwards [self_mem_nhdsWithin,increase q w hb β ρ hL] with h hh he r t hr ht
  refine ⟨?_,contrast_bound w.pos ρ j hh p _⟩
  rw [contrast_sub]
  rcases le_total r t with hrt|htr
  · rw [abs_of_nonneg (sub_nonneg.mpr hrt)]
    exact (he r t hr ht hrt).trans (le_abs_self _)
  rw [abs_sub_comm t r,abs_of_nonneg (sub_nonneg.mpr htr),
    abs_sub_comm (contrast _ _ _ _ _ _)]
  exact (he t r ht hr htr).trans (le_abs_self _)

/-- In particular, no time gap at all is lost at the initial reading. -/
theorem all_times (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      let Y := meter a ρ j h
      let R := future β ρ w j h t
      L * |t| ≤ |contrast a ρ j h p R| ∧
      |contrast a ρ j h p R| ≤ a*|p|/h * ‖Y*R-R*Y‖ := by
  filter_upwards [self_mem_nhdsWithin,intervals q w hb β ρ hL] with h hh he t ht
  refine ⟨?_,contrast_bound w.pos ρ j hh p _⟩
  have hx := (he 0 t (by simpa using q.duration.le) ht).1
  rwa [sub_zero,contrast_sub,show future β ρ w j h 0 = meter a ρ j h from view_zero _ _ _,contrast_zero w.pos ρ j hh,sub_zero] at hx

/-- Direct operator estimate for every ordered pair of endpoints. -/
theorem increments (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t : ℝ, |r| ≤ T → |t| ≤ T →
      let Y := meter a ρ j h
      let B := future β ρ w j h t - future β ρ w j h r
      L * |t-r| ≤ a*|p|/h * ‖Y*B-B*Y‖ := by
  filter_upwards [intervals q w hb β ρ hL] with h he r t hr ht
  exact (he r t hr ht).1.trans (he r t hr ht).2

theorem from_origin (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      let Y := meter a ρ j h
      let B := future β ρ w j h t
      L * |t| ≤ a*|p|/h * ‖Y*B-B*Y‖ := by
  filter_upwards [all_times q w hb β ρ hL] with h he t ht
  exact (he t ht).1.trans (he t ht).2

theorem velocity_floor (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      let Y := meter a ρ j h
      let B := rate β ρ w j h t
      L ≤ a*|p|/h * ‖Y*B-B*Y‖ := by
  filter_upwards [self_mem_nhdsWithin,rate_floor q w hb β ρ hL] with h hh he t ht
  exact (he t ht).trans ((le_abs_self _).trans (contrast_bound w.pos ρ j hh p _))

/-- Quantitative distance from every operator in the initial meter's commutant,
without assuming a common norm bound on the substitutes. -/
theorem dist_commuting (ha : 0 < a) (ρ : TorusQuantum.Width) (j : Fin 5) (hh : 0 < h)
    (p : ℝ) {B : End} (hc : Commute (meter a ρ j h) B) (R : End) :
    |contrast a ρ j h p R| ≤ 2 * ‖B-R‖ := by
  have hz : contrast a ρ j h p B = 0 := by
    rw [contrast,expect,expect,invisible ha ρ j hh p hc,sub_self]
  rw [← sub_zero (contrast _ _ _ _ _ R),← hz,abs_sub_comm,contrast,contrast,
    sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (Osgood.expect_le ((pulse_norm _ _ _ _ _ _).trans vacuum_unit).le le_rfl)
    (Osgood.expect_le vacuum_unit.le le_rfl))

/-- A common lower bound even when the contrast window or model operators
are chosen as a function of h. -/
theorem commuting_increments (q : Launch u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ r t : ℝ, |r| ≤ T → |t| ≤ T → ∀ B : End,
      Commute (meter a ρ j h) B →
        L * |t-r| ≤ 2 * ‖B - (future β ρ w j h t - future β ρ w j h r)‖ := by
  filter_upwards [self_mem_nhdsWithin,intervals q w hb β ρ hL] with h hh he r t hr ht B hc
  exact (he r t hr ht).1.trans (dist_commuting w.pos ρ j hh p hc _)

theorem commuting_origin (q : Launch u a j p T ε γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (hL : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∀ B : End,
      Commute (meter a ρ j h) B → L * |t| ≤ 2 * ‖B - future β ρ w j h t‖ := by
  filter_upwards [self_mem_nhdsWithin,all_times q w hb β ρ hL] with h hh he t ht B hc
  exact (he t ht).1.trans (dist_commuting w.pos ρ j hh p hc _)

#print axioms increments
#print axioms from_origin
#print axioms velocity_floor
#print axioms commuting_increments
#print axioms commuting_origin

#print axioms rate_floor
#print axioms increase
#print axioms intervals
#print axioms all_times
end ADM.Slice.Kick
