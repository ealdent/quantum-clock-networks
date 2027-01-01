import SliceNeutralPointEntry

/-! # A genuine unequal-time commutator for the 01 component at arbitrary positions -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusSpace (R Point eval axis avg avg_apply avg_translate translate eval_translate)
open TorusAtlas (Atlas Ball weaken cutoff includeFinite project)
open TorusAtlas.Clip (Window Labels domain data data_mem time time_mem compact compactSet
  mem_compactSet compact_subset uniform_sections)
open LatticeChart (shifted shifted_scale shifted_add shifted_delta)
open AntiWick (Invariant turn)
open AntiWick.Infinite (neutral physical operator Space End)
open AntiWick.Infinite.Packet (circle orbit orbit_bound orbit_continuous orbit_invariant husimi husimi_orbit)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000
variable {s c a : ℝ} {u : Atlas s c}
open Motion (WaveBounds Launch)
open Motion.Readout (speed speed_pos)
open Sharp.Free (path)

variable {p T ε L : ℝ} {γ : ℝ → TorusAtlas.State}

/-- An upper bound on the shear calibration over the entire clipped time line. -/
def maxGain (s a : ℝ) := a⁻¹ / Real.exp (2*(s-a)) * Real.sqrt 2

theorem gain_bound (s t : ℝ) (ha : 0 < a) : gain s a t ≤ maxGain s a := by
  have hs : s-a ≤ time s a (s+t) := le_max_left _ _
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (inv_pos.mpr ha).le (Real.exp_pos _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (by norm_num)))) (Real.sqrt_nonneg _)

private theorem scale_bracket {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : E →L[ℂ] E) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    ‖((r:ℂ) • A) * ((d:ℂ) • B) - ((d:ℂ) • B) * ((r:ℂ) • A)‖ =
      r*d*‖A*B-B*A‖ := by
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,
    mul_comm (d:ℂ),← smul_sub,norm_smul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hd]

/-- The same Planck threshold works for all positions and all signed times, including
    h-dependent times arbitrarily close to launch. The indices 0 and 1 are spatial. -/
theorem entry_floor (q : Launch u a 2 p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hL : L < speed u a 2 p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∀ x y : Point,
      let A := evolved β ρ w h 0 x 0 1
      let B := evolved β ρ w h t y 0 1
      L * |t| * h ≤ (a * |p| * maxGain s a ^ 2) * ‖A*B-B*A‖ := by
  filter_upwards [self_mem_nhdsWithin,Kick.from_origin q w hb β ρ hL] with h hh hF t ht x y
  have hh' : 0 < h := hh
  have hw := w.pos
  have he := hF t ht
  dsimp only at he ⊢
  have hi : Motion.Readout.meter a ρ 2 h =
      (gain s a 0 : ℂ) • evolved β ρ w h 0 x 0 1 := by
    rw [evolved,view_zero,entry_eq]
  rw [hi,← evolved_entry_eq β ρ w h t y,scale_bracket _ _ (gain_pos _ _ hw)
    (gain_pos _ _ hw)] at he
  have hs : gain s a 0 * gain s a t ≤ maxGain s a ^ 2 := by
    rw [sq]
    exact mul_le_mul (gain_bound _ _ hw) (gain_bound _ _ hw) (gain_pos _ _ hw).le
      ((gain_pos s 0 hw).le.trans (gain_bound _ _ hw))
  rw [div_mul_eq_mul_div,le_div_iff₀ hh'] at he
  rw [← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (mul_nonneg hw.le (abs_nonneg _))) (norm_nonneg (E:=End) _))

theorem entry_conflict (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0 < |t| → |t| ≤ T →
      ∀ x y : Point, ¬ Commute (evolved β ρ w h 0 x 0 1) (evolved β ρ w h t y 0 1) := by
  obtain ⟨p,T,ε,γ,_,q⟩ := Motion.launch w 2 zero_lt_one
  have hp := speed_pos w.pos q.clock
  refine ⟨T,q.duration,?_⟩
  filter_upwards [self_mem_nhdsWithin,entry_floor q w hb β ρ (half_lt_self hp)]
    with h hh he t ht ht' x y hxy
  have h₁ := he t ht' x y
  dsimp only at h₁
  rw [hxy.eq,sub_self,norm_zero (E:=End),mul_zero] at h₁
  exact (mul_pos (mul_pos (half_pos hp) ht) (show 0 < h from hh)).not_ge h₁

#print axioms entry_floor
#print axioms entry_conflict
end ADM.Slice.NeutralPoint
