import SliceLocalSlopeBase

/-! # The change of a variable weight on a fixed event fiber -/
noncomputable section
namespace ADM.Slice.Local.Slope
open Pair Filter
open LocalWeight (Dom Fixed oneGen pulseGen one_congr)
open Sample.Binary (weights site probe inclined inclined_jet inclined_good inclined_origin
  response pulse_slope coord)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {R A : Surface} {h : ℝ} {Q B : Jet → Op E}
  {k : Fin 3} {K L : Module.End ℂ (Dom F i₀ E)}
  {m : V →L[ℝ] ℝ} {v : E} {Φ Ψ : Dom F i₀ E}

theorem centered_fixed (F : Bool → Frame) (i₀ : Bool) (A : Surface) (m : V →L[ℝ] ℝ)
    (v : E) (R : Surface) : Fixed (centered F i₀ A m v) R := by
  intro R' _ he
  change reading A 0 m R' • v = reading A 0 m R • v
  simp only [reading,he]

private theorem branch_centered (hg : Good (Multi.chart F i₀) site A)
    (i : Bool) (h : ℝ) (R : Surface) (m : V →L[ℝ] ℝ) (v : E) :
    (Multi.branch F i₀ E i h (regular_one site) (regular_zero site)
      (centered F i₀ R m v)).val A =
        (-Complex.I * (h:ℂ)) • m ((F i).n (jet A 0)) • v := by
  change (-Complex.I * (h:ℂ)) • delta (Multi.chart F i₀) site (deform (F i) 1 0)
    (fun C => reading R 0 m C • v) A = _
  have hd := (Multi.point F i₀ i (regular_one site) (regular_zero site)).regular hg
  rw [delta_at hg,vary_coord (Test.const _ _ v) hg R (x:=0) (by simp [site]) m hd]
  simp [vary,deform]

theorem diff_centered (hg : Good (Multi.chart F i₀) site A) (p q : Op E)
    (h : ℝ) (R : Surface) (m : V →L[ℝ] ℝ) (v : E) :
    (oneGen F i₀ (weights p) h (centered F i₀ R m v)).val A -
    (oneGen F i₀ (weights q) h (centered F i₀ R m v)).val A =
      (m ((F false).n (jet A 0)) - m ((F true).n (jet A 0))) •
        ((-Complex.I * (h:ℂ)) • (p v - q v)) := by
  simp only [oneGen,Multi.gen_apply,Submodule.coe_sum,Finset.sum_apply,Sample.post_apply,branch_centered hg]
  simp only [Fintype.sum_bool,weights,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,← Complex.coe_smul,map_smul,Complex.ofReal_sub]
  module

/-- A marked-event preserving line kills the correction exactly. The
remaining difference is a normal contrast times a change in the weight. -/
theorem Acts.difference (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site A) (he : A 0 = R 0) (m : V →L[ℝ] ℝ) (v : E) :
    let Φ := centered F i₀ R m v
    (K Φ - oneGen F i₀ (weights (Q (jet R 0))) h Φ).val A =
      (m ((F false).n (jet A 0)) - m ((F true).n (jet A 0))) •
        ((-Complex.I * (h:ℂ)) • (Q (jet A 0) v - Q (jet R 0) v)) := by
  intro Φ
  have hz : Φ.val A = 0 := by
    change reading R 0 m A • v = 0
    simp [reading,he]
  rw [Submodule.coe_sub,Pi.sub_apply,ha.unit Φ A hg,hz,map_zero,add_zero]
  exact diff_centered hg _ _ h R m v

#print axioms diff_centered
#print axioms Acts.difference
end ADM.Slice.Local.Slope
