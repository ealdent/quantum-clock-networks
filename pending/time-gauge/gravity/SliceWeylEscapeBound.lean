import SliceWeylEscapeTrack

/-! # Any fixed energy window loses both clock states as the error falls. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Escape
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open MeasureTheory
open scoped InnerProduct Real
variable {a E T b : ℝ} {μ ν : Occ} {v w : Space}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

variable {d : ℝ}

structure Clock (T d b : ℝ) (v w : Space) : Prop where
  v_unit : ‖v‖ = 1
  w_unit : ‖w‖ = 1
  v_neutral : toAmbient v ∈ neutral
  w_neutral : toAmbient w ∈ neutral
  tracks : ∃ z, Tracks T d v w z b

theorem Clock.symm (h : Clock T d b v w) : Clock T (-d) b w v := by
  obtain ⟨z,hz⟩ := h.tracks
  exact ⟨h.w_unit,h.v_unit,h.w_neutral,h.v_neutral,_,hz.symm⟩

theorem rational_forbidden {r : ℚ} (hr : ¬ ∃ m : ℤ, r = 2*m) : Forbidden (r:ℝ) :=
  fun _ _ _ _ hμ hν he => hr (Parity.rational_gap hν hμ he)

/-- For any fixed occupation, the bound on its amplitude is linear in the error.
The constant can depend on the occupation, frequency and time interval. -/
theorem one_bound (hT : 0 < T) (hd : Forbidden d) (μ : Occ) :
    ∃ C : ℝ, ∀ {b : ℝ} {v w : Space}, Clock T d b v w → ‖incl v μ‖ ≤ C * b := by
  by_cases hm : ¬ HasZero μ ∧ charge μ = 0
  · obtain ⟨a,ha,hlo⟩ := mismatch hT (hd.missing hm.1 hm.2)
    refine ⟨2/a,?_⟩
    intro b v w h
    obtain ⟨z,hz⟩ := h.tracks
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    by_cases hn : incl v μ = 0
    · rw [hn,norm_zero,zero_mul]
      exact mul_nonneg zero_le_two ((norm_nonneg _).trans (hz 0 ⟨le_rfl,hT.le⟩).1)
    rw [mul_comm _ a]
    exact (le_div_iff₀ (norm_pos_iff.mpr hn)).mp
      (hlo w h.w_neutral h.w_unit _ (hz.bound h.v_unit h.w_unit hn))
  · refine ⟨0,?_⟩
    intro b v w h
    have he : incl v μ = 0 := by
      by_contra hn
      exact hm (support h.v_neutral hn)
    rw [he,norm_zero,zero_mul]

theorem window_bound (hT : 0 < T) (hd : Forbidden d) (B : ℝ) :
    ∃ C : ℝ, ∀ {b : ℝ} {v w : Space}, Clock T d b v w → Low.weight B v ≤ C * b^2 := by
  choose C hc using one_bound hT hd
  refine ⟨∑ μ ∈ (Low.finite B).toFinset, C μ ^ 2,?_⟩
  intro b v w h
  rw [Low.weight,Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc μ h) _

theorem no_exact (hT : 0 < T) (hd : Forbidden d) : ¬Clock T d 0 v w := by
  intro h
  have hz : incl v = 0 := by
    apply lp.ext
    funext μ
    obtain ⟨C,hc⟩ := one_bound hT hd μ
    have h0 := hc h
    rw [mul_zero,norm_le_zero_iff] at h0
    exact h0
  have he := congrArg norm hz
  rw [LinearIsometry.norm_map,h.v_unit,norm_zero] at he
  exact one_ne_zero he
#print axioms Clock.symm
#print axioms rational_forbidden
#print axioms one_bound
#print axioms window_bound
#print axioms no_exact

end Tidal.Fock.Escape

end ADM.Slice
