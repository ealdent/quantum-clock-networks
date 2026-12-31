import SliceKickTrack

/-! # Unequal-time shear metric commutators in the full neutral theory -/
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


/-- A single quantum ensemble, fixed before the measurement time is chosen,
recovers the signed classical signal from the unequal-time commutator. -/
theorem signed_limit (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      let Y := meter a ρ j h
      let B := future β ρ w j h t
      (a*p/h) * (mixture ρ j h p (Y*B-B*Y)).im - pointer u a γ j t) := by
  intro η hη
  filter_upwards [self_mem_nhdsWithin, tracks q w hb β ρ _ (half_pos hη),
    (error_limit a ρ p).eventually (gt_mem_nhds (half_pos hη))] with h hh ht he t hit
  let Y := meter a ρ j h
  let B := future β ρ w j h t
  let d := difference ρ j h p B
  let z := (a*p/h) * (mixture ρ j h p (Y*B-B*Y)).im
  have hs : |d-z| < η/2 := (signed w.pos ρ j hh p (future_bound β ρ w j h t)).trans_lt he
  change |z - pointer u a γ j t| < η
  have e : z - pointer u a γ j t = (d - pointer u a γ j t) - (d-z) := by ring
  rw [e]
  exact (abs_sub _ _).trans_lt ((add_lt_add (ht t hit) hs).trans_eq (add_halves η))

/-- A pure, strictly intermediate coherent momentum gives the same imaginary
part, though this individual witness may depend on the queried time. -/
theorem fixed_witness (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t, |t| ≤ T →
      let Y := meter a ρ j h
      let B := future β ρ w j h t
      ∃ r ∈ Ioo (0:ℝ) 1, let x := packet ρ j h (r*p)
        |(a*p/h) * (⟪x,(Y*B-B*Y) x⟫_ℂ).im - pointer u a γ j t| < δ := by
  filter_upwards [signed_limit q w hb β ρ δ hδ] with h hh t ht
  let Y := meter a ρ j h
  let B := future β ρ w j h t
  obtain ⟨r,hr,he⟩ := mixture_witness ρ j h p (Y*B-B*Y)
  refine ⟨r,hr,?_⟩
  change |a*p/h * (entry ρ j h p (Y*B-B*Y) r).im - pointer u a γ j t| < δ
  rw [he]
  exact hh t ht

/-- Uniform coefficient lower bound up to any absolute tolerance in
the classical units. No shrinking inequality between t and h is required. -/
theorem fixed (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t, |t| ≤ T →
      let Y := meter a ρ j h
      let B := future β ρ w j h t
      |pointer u a γ j t| - δ ≤ a*|p|/h * ‖Y*B-B*Y‖ := by
  filter_upwards [self_mem_nhdsWithin,signed_limit q w hb β ρ δ hδ] with h hh hh' t ht
  have hp : 0 < h := hh
  let Y := meter a ρ j h
  let B := future β ρ w j h t
  let z := (a*p/h) * (mixture ρ j h p (Y*B-B*Y)).im
  have he : |z - pointer u a γ j t| < δ := hh' t ht
  have hl : |pointer u a γ j t| - δ ≤ |z| := by
    have := abs_sub_abs_le_abs_sub (pointer u a γ j t) z
    rw [abs_sub_comm] at this
    linarith
  refine hl.trans ?_
  have ha := w.pos
  unfold z
  rw [abs_mul,abs_div,abs_mul a,abs_of_pos ha,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
    (mixture_bound ρ j h p (Y*B-B*Y))) (by positivity)

theorem pointer_lower (q : Launch u a j p T ε γ) (ha : 0 < a) (ht : |t| ≤ T) :
    speed u a j p * |t| ≤ |pointer u a γ j t| := by
  have hx := Motion.Readout.separated ha q.clock q.segment.margin ht
    (show |(0:ℝ)| ≤ T by simpa using q.duration.le)
  rw [show pointer u a γ j 0 = 0 by rw [pointer,q.clock.zero,mul_zero],sub_zero,sub_zero] at hx
  exact hx

/-- A positive lower bound uniform in t on every subinterval away from launch. -/
theorem fixed_lower (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t, τ ≤ |t| → |t| ≤ T →
      let Y := meter a ρ j h
      let B := future β ρ w j h t
      speed u a j p * |t| / (2*a*|p|) * h ≤ ‖Y*B-B*Y‖ := by
  have hs := speed_pos w.pos q.clock
  have ha := w.pos
  have hp := abs_pos.mpr q.nonzero
  filter_upwards [self_mem_nhdsWithin, fixed q w hb β ρ
    (half_pos (mul_pos hs hτ))] with h hh he t hl ht
  let Y := meter a ρ j h
  let B := future β ρ w j h t
  have hj : speed u a j p * |t|/2 ≤ a*|p|/h * ‖Y*B-B*Y‖ := by
    refine le_trans ?_ (he t ht)
    linarith [pointer_lower q w.pos ht,mul_le_mul_of_nonneg_left hl hs.le]
  have hh' : 0 < h := hh
  dsimp only
  field_simp at hj ⊢
  linarith

#print axioms signed_limit
#print axioms fixed_witness
#print axioms fixed
#print axioms fixed_lower
end ADM.Slice.Kick
