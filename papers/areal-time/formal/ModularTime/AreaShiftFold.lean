import ModularTime.AreaShiftSlope

/-! Folding the unwrapped action at the cut. The compact minimizer is a
global unconstrained minimizer, so the first variation is exact even at the cut. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def reduced (t y a : ℝ) := (1-y)*chord a+y*(t-a)^2
def raw (t y : ℝ) := sInf (reduced t y '' Icc (-π) π)

variable {t y a : ℝ}

theorem raw_cont (t : ℝ) : Continuous (raw t) := by
  unfold raw
  apply isCompact_Icc.continuous_sInf (f := reduced t)
  change Continuous (fun p : ℝ × ℝ => reduced t p.1 p.2)
  unfold reduced chord
  fun_prop

theorem reduced_scale (hy : y ∈ Ioo (0:ℝ) 1) (t a : ℝ) :
    reduced t y a / (y*(1-y)) = action a t y := by
  have hp := hy.1
  have hn := sub_pos.mpr hy.2
  unfold reduced action
  field_simp

theorem fold_angle (ht : |t| ≤ π) (a : ℝ) :
    ∃ b ∈ Icc (-π) π, chord b ≤ chord a ∧ (t-b)^2 ≤ (t-a)^2 := by
  have hp := pi_pos
  obtain ⟨htl,htr⟩ := abs_le.mp ht
  have h0 : chord 0 ≤ chord a := by
    simpa [show chord 0=0 by simp [chord]] using chord_nonneg a
  rcases le_total a (-2*π) with h|h
  · exact ⟨0,⟨by linarith,hp.le⟩,h0,by
      nlinarith only [mul_nonneg (show 0 ≤ -a by linarith) (show 0 ≤ 2*t-a by linarith)]⟩
  rcases le_total a (-π) with g|g
  · exact ⟨-2*π-a,⟨by linarith,by linarith⟩,by
      rw [show -2*π-a=-(2*π+a) by ring,chord,chord,cos_neg,add_comm (2*π),cos_add_two_pi],by
      nlinarith only [mul_nonneg (show 0 ≤ t+π by linarith) (show 0 ≤ -π-a by linarith)]⟩
  rcases le_total a π with k|k
  · exact ⟨a,⟨g,k⟩,le_rfl,le_rfl⟩
  rcases le_total a (2*π) with f|f
  · exact ⟨2*π-a,⟨by linarith,by linarith⟩,by rw [chord,chord,cos_two_pi_sub],by
      nlinarith only [mul_nonneg (sub_nonneg.mpr htr) (sub_nonneg.mpr k)]⟩
  exact ⟨0,⟨by linarith,hp.le⟩,h0,by
    nlinarith only [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ a-2*t by linarith)]⟩

theorem pick (ht : |t| ≤ π) (hy : y ∈ Ioo (0:ℝ) 1) :
    ∃ a : ℝ, |a| ≤ π ∧ raw t y = reduced t y a ∧
      ∀ b : ℝ, reduced t y a ≤ reduced t y b := by
  have hc : Continuous (reduced t y) := by unfold reduced chord; fun_prop
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show -π ≤ π by linarith [pi_pos])) hc.continuousOn
  refine ⟨a,abs_le.mpr ha,?_,?_⟩
  · apply (IsLeast.csInf_eq ?_)
    refine ⟨mem_image_of_mem _ ha,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact hm hb
  intro b
  obtain ⟨z,hz,hc',hq⟩ := fold_angle ht b
  apply le_trans (show reduced t y a ≤ reduced t y z from hm hz)
  exact add_le_add (mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr hy.2.le))
    (mul_le_mul_of_nonneg_left hq hy.1.le)

end ModularTime.Gowdy.HistoryReader.Shift
