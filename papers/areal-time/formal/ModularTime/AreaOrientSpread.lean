import ModularTime.AreaOrientArc

/-! The angular width at a maximum costs at least twice the arcsine of
four pi over the ceiling, even for an off-center interval of slopes. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Orientation
open Real Set MeasureTheory Filter Topology Level
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {a b C : ℝ}

theorem arc_mem (hc : 0 < C) (h : |a| ≤ C) : a/C ∈ Icc (-1:ℝ) 1 := by
  apply abs_le.mp
  rw [abs_div,abs_of_pos hc,div_le_one hc]
  exact h

theorem cap (ha : |a| ≤ C) (hb : |b| ≤ C) (hw : 8*π ≤ b-a) :
    4*π ≤ C := by
  linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2,hw]

theorem spread (ha : |a| ≤ C) (hb : |b| ≤ C) (hw : 8*π ≤ b-a) :
    2*arcsin (4*π/C) ≤ arcsin (b/C)-arcsin (a/C) := by
  have hp := cap ha hb hw
  have hc : 0 < C := by linarith only [hp,pi_pos]
  let x := arcsin (b/C)
  let y := arcsin (a/C)
  have h₁ : y ≤ x := arcsin_le_arcsin (div_le_div_of_nonneg_right
    (by linarith only [hw,pi_pos]) hc.le)
  have h₂ : x-y ≤ π := by
    unfold x y
    linarith only [arcsin_le_pi_div_two (b/C),neg_pi_div_two_le_arcsin (a/C)]
  have h₃ : sin x - sin y = b/C-a/C := by
    rw [sin_arcsin' (arc_mem hc hb),sin_arcsin' (arc_mem hc ha)]
  rw [sin_sub_sin] at h₃
  have h₄ := mul_le_of_le_one_right (show 0 ≤ 2*sin ((x-y)/2) from
    mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith only [pi_pos,h₂]))) (cos_le_one ((x+y)/2))
  have h₅ : 4*π/C ≤ sin ((x-y)/2) := by
    have hh := div_le_div_of_nonneg_right hw hc.le
    rw [sub_div,show 8*π/C=2*(4*π/C) by ring] at hh
    linarith only [h₄,h₃,hh]
  have hm : (x-y)/2 ∈ Icc (-(π/2)) (π/2) := by constructor <;> linarith [pi_pos]
  have ht := arcsin_le_arcsin h₅
  rw [arcsin_sin' hm] at ht
  change 2*arcsin (4*π/C) ≤ x-y
  linarith only [ht]

end ModularTime.Gowdy.HistoryReader.Orientation
