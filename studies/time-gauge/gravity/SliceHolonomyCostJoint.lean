import SliceHolonomyCostOutside

/-! # Quantitative joint surfaces that converge in the uniform first jet -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout SmoothFamily)
open LocalAction.Torus (EU Periodic spatial chord chord_nonneg)
open Events (component component_local)
open Reduction (Fixed Moves Response)
open scoped Topology ContDiff InnerProductSpace Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1800000

variable {E W Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [TopologicalSpace Ω] [CompactSpace Ω]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {T : Transport E}
  {O B : Surface} {h b k R r t c D σ : ℝ} {x y z v w : X}
  {G : ℝ → X → Op W} {J : W →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}

def Joint (F : Ω → Frame) (r t : ℝ) (z y : X) (B : Surface) (d : ℝ) : Prop :=
  B ∈ EU F spatial ∧ jet B z = jet (horizontal r) z ∧
  jet B y = jet (horizontal t) y ∧
  ∀ u, ‖jet B u - jet (horizontal r) u‖ < d

theorem Charged.at_joint {d : ℝ} (hc : Charged F T M O v w k r t z y σ)
    (hb : Joint F r t z y B d) :
    σ ≤ price F T M O v w r t y B ∧ σ ≤ price F T M O v w t r z B :=
  hc.every B hb.1 z y (congrArg Prod.fst hb.2.1) (congrArg Prod.fst hb.2.2.1)

omit [TopologicalSpace Ω] [CompactSpace Ω] in
/-- An explicit smooth graph with height and slope below ρ. -/
theorem joint {δ d ρ : ℝ} (hδ : 0 < δ)
    (hm : ∀ x, ∀ Z : Jet, ‖Z‖ < δ → jet (horizontal r) x + Z ∈ Multi.common F)
    (hd : 0 < d) (hz : d < chord z y) (hρ : 0 < ρ) (hb : ρ ≤ δ)
    (ht : (π + 2) * |t-r| ≤ d * ρ) :
    ∃ B, Joint F r t z y B ρ := by
  obtain ⟨i,a,hi⟩ := LocalAction.Torus.chord_coordinate hz
  have hi' : (π+2)/ρ * |t-r| < |ConeGraph.coord i a y - ConeGraph.coord i a z| := by
    refine lt_trans ?_ hi
    rw [div_mul_eq_mul_div,div_lt_iff₀ hρ]
    exact ht.trans_lt (by nlinarith only [mul_pos hd hρ])
  have hne : ConeGraph.coord i a y ≠ ConeGraph.coord i a z :=
    sub_ne_zero.mp (abs_pos.mp (lt_of_le_of_lt (by positivity) hi'))
  have he := ConeGraph.bridge_realizes hne r t
  have hs := ConeGraph.bridge_small hρ hi'
  refine ⟨slopeGraph (ConeGraph.bridge i a z y r t),
    EU.of_height hδ hm he.smooth he.periodic (fun u =>
      ⟨(hs u).1.trans_le hb,(hs u).2.trans_le hb⟩),
    LocalAction.Torus.graph_at_flat (he.smooth.differentiable (by simp) z) he.left he.slope_left,
    LocalAction.Torus.graph_at_flat (he.smooth.differentiable (by simp) y) he.right he.slope_right,?_⟩
  intro u
  rw [LocalAction.Torus.graph_increment (he.smooth.differentiable (by simp) u) r,
    add_sub_cancel_left,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,
    ContinuousLinearMap.opNorm_prod,Prod.norm_def,norm_zero,norm_zero]
  exact max_lt (max_lt (hs u).1 hρ) (max_lt (hs u).2 hρ)

/-- The cubic loss on an excluded ball suggests the scale |t-r|^(1/3). -/
def scale (r t : ℝ) := |t-r| ^ ((1:ℝ)/3)

theorem scale_pos (hne : t ≠ r) : 0 < scale r t :=
  Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) _

theorem scale_pow (r t : ℝ) : (scale r t)^3 = |t-r| := by
  simpa only [scale,one_div,Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (abs_nonneg (t-r)) (by decide : (3:ℕ) ≠ 0)

theorem scale_sq (r t : ℝ) : (scale r t)^2 = |t-r| ^ ((2:ℝ)/3) := by
  rw [scale,← Real.rpow_mul_natCast (abs_nonneg _) _ 2]
  norm_num

theorem scale_limit (r : ℝ) : Tendsto (scale r) (𝓝 r) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => |t-r|) (𝓝 r) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => |t-r|) by fun_prop).tendsto r
  simpa only [scale,Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)] using
    ht.rpow_const (p:=(1:ℝ)/3) (Or.inr (by norm_num))

#print axioms Charged.at_joint
#print axioms joint
#print axioms scale_limit
#print axioms scale_pow
#print axioms scale_sq
end ADM.Slice.Holonomy
