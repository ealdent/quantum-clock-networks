import SliceKickFixed

/-! # Obstruction on only two preparations, including a perturbed initial meter -/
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


theorem commute_bound {X Y B : End} (hB : ‖B‖ ≤ 1) (hc : Commute X B) :
    ‖Y*B-B*Y‖ ≤ 2 * ‖Y-X‖ := by
  have he : Y*B-B*Y = (Y-X)*B - B*(Y-X) := by
    rw [sub_mul,mul_sub,hc.eq]; abel
  rw [he,two_mul]
  have hl : ‖(Y-X)*B‖ ≤ ‖Y-X‖ := (norm_mul_le (Y-X) B).trans
    (mul_le_of_le_one_right (norm_nonneg (Y-X)) hB)
  have hr : ‖B*(Y-X)‖ ≤ ‖Y-X‖ := (norm_mul_le B (Y-X)).trans
    (mul_le_of_le_one_left (norm_nonneg (Y-X)) hB)
  exact (norm_sub_le ((Y-X)*B) (B*(Y-X))).trans (add_le_add hl hr)

/-- All contractions, without requiring symmetry. -/
theorem commuting (ha : 0 < a) (ρ : TorusQuantum.Width) (j : Fin 5)
    (hh : 0 < h) (p : ℝ) {B : End} (hB : ‖B‖ ≤ 1)
    (hc : Commute (meter a ρ j h) B) :
    gap ρ j h p B ≤ error a ρ h p := by
  simpa only [hc.eq,sub_self,@norm_zero End _,mul_zero,zero_add] using compare ha ρ j hh p hB

def discrepancy (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B R : End) :=
  |expect B (packet ρ j h p) - expect R (packet ρ j h p)| +
    |expect B vacuum - expect R vacuum|

theorem discrepancy_bound (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B R : End) :
    discrepancy ρ j h p B R ≤ 2*‖B-R‖ := by
  rw [discrepancy,two_mul]
  exact add_le_add (Osgood.expect_le (packet_norm ρ j h p).le le_rfl)
    (Osgood.expect_le vacuum_unit.le le_rfl)

theorem gap_discrepancy (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B R : End) :
    gap ρ j h p R ≤ discrepancy ρ j h p B R + gap ρ j h p B := by
  let b := difference ρ j h p B
  let r := difference ρ j h p R
  have he : |r-b| ≤ discrepancy ρ j h p B R := by
    rw [abs_sub_comm]
    unfold b r difference discrepancy
    rw [sub_sub_sub_comm]
    exact abs_sub _ _
  exact (show |r| ≤ |r-b| + |b| from
    by simpa only [sub_add_cancel] using (abs_add_le (r-b) b)).trans (add_le_add_right he _)

/-- Either an error in one of two later expectations, or a first-order error in
the initial operator. The small-h threshold is independent of both replacements. -/
theorem obstruction (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t, |t| ≤ T →
      ∀ X B : End, ‖B‖ ≤ 1 → Commute X B →
        |pointer u a γ j t| - δ ≤
          discrepancy ρ j h p B (future β ρ w j h t) +
          (2*a*|p|/h)*‖meter a ρ j h-X‖ := by
  filter_upwards [self_mem_nhdsWithin,tracks q w hb β ρ _ (half_pos hδ),
    (error_limit a ρ p).eventually (gt_mem_nhds (half_pos hδ))] with h hh he hv t ht X B hB hc
  let R := future β ρ w j h t
  let Y := meter a ρ j h
  have hh' : 0 < h := hh
  have ha := w.pos
  have hm : |pointer u a γ j t| - gap ρ j h p R < δ / 2 := by
    unfold gap
    refine (abs_sub_abs_le_abs_sub _ _).trans_lt ?_
    rw [abs_sub_comm]
    exact he t ht
  have hq : gap ρ j h p B ≤ 2*a*|p|/h * ‖Y-X‖ + error a ρ h p := by
    refine (compare ha ρ j hh' p hB).trans (add_le_add_right ?_ _)
    exact (mul_le_mul_of_nonneg_left (commute_bound (Y:=Y) hB hc)
      (by positivity : 0 ≤ a*|p|/h)).trans_eq (by ring)
  change _ ≤ discrepancy ρ j h p B R + _ * ‖Y-X‖
  change error a ρ h p < δ / 2 at hv
  linarith only [gap_discrepancy ρ j h p B R,hm,hq,hv]

theorem commuting_distance (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t, τ ≤ |t| → |t| ≤ T →
      ∀ B : End, ‖B‖ ≤ 1 → Commute (meter a ρ j h) B →
        speed u a j p * |t| / 4 ≤ ‖B - future β ρ w j h t‖ := by
  have hv := speed_pos w.pos q.clock
  filter_upwards [obstruction q w hb β ρ (half_pos (mul_pos hv hτ))]
    with h he t ht hT B hB hc
  have hx := he t hT _ _ hB hc
  rw [sub_self,@norm_zero End _,mul_zero,add_zero] at hx
  have hl := hx.trans (discrepancy_bound ρ j h p B _)
  linarith only [hl,pointer_lower q w.pos hT,mul_le_mul_of_nonneg_left ht hv.le]

#print axioms commuting
#print axioms obstruction
#print axioms commuting_distance
end ADM.Slice.Kick
