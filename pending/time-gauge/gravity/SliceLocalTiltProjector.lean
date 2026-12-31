import SliceLocalTiltBase
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # A weak product rule separates the two projection derivatives -/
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
open scoped InnerProductSpace
variable {z : Jet} {f g : Frame}

/-- Differentiate the scalar identity between the inner products. This
avoids any derivative of a product in the operator norm. -/
theorem projected_zero {P : ℝ → Op E} {D : E → E}
    (hd : ∀ x, HasDerivAt (fun t => P t x) (D x) 0)
    (hp : ∀ᶠ t in 𝓝 0, P t * P t = P t ∧ ∀ x y : E, ⟪P t x,y⟫_ℂ = ⟪x,P t y⟫_ℂ)
    (hk : ∀ x, P 0 (D x) = 0) (v : E) : D v = 0 := by
  have hs := hp.self_of_nhds.2
  have hf : (fun t => ⟪P t (D v),P t v⟫_ℂ) =ᶠ[𝓝 (0:ℝ)] fun t => ⟪D v,P t v⟫_ℂ := by
    filter_upwards [hp] with t ht
    rw [ht.2,← ContinuousLinearMap.mul_apply,ht.1]
  have h₁ := (hd (D v)).inner ℂ (hd v)
  have h₂ := (hasDerivAt_const (0:ℝ) (D v)).inner ℂ (hd v)
  have he := h₁.unique (h₂.congr_of_eventuallyEq hf)
  rw [hk,← hs (D (D v)) v,hk,inner_zero_left,inner_zero_left,inner_zero_left,
    zero_add,add_zero] at he
  exact (inner_self_eq_zero (𝕜:=ℂ)).mp he.symm

private theorem blocks {q : Op E} (hp : q*q=q) {x y : E}
    (he : q x + (1-q : Op E) y = 0) : q x = 0 ∧ (1-q : Op E) y = 0 := by
  have ht := congrArg q he
  simp only [map_add,map_zero,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    map_sub,← ContinuousLinearMap.mul_apply,hp,sub_self,add_zero] at ht
  exact ⟨ht,by rwa [ht,zero_add] at he⟩

theorem velocity_deriv (hq : DifferentiableAt ℝ (fun w => Q w v) z) (f : Frame) (l : Cov) :
    HasDerivAt (fun t : ℝ => Q (z + t • tilt f z l) v) (velocity Q f z l v) 0 := by
  have h : HasDerivAt (fun t : ℝ => z + t • tilt f z l) (tilt f z l) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (tilt f z l)).const_add z
  exact hq.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

theorem separate_tilt {l : Cov}
    (hq : ∀ x : E, DifferentiableAt ℝ (fun w => Q w x) z)
    (hp : ∀ᶠ w in 𝓝 z, Q w * Q w = Q w ∧ ∀ x y : E, ⟪Q w x,y⟫_ℂ = ⟪x,Q w y⟫_ℂ)
    (ht : ∀ x : E, tilted F Q z l x = 0) (i : Bool) (v : E) :
    velocity Q (F i) z l v = 0 := by
  have hb (x : E) := blocks (q:=Q z) hp.self_of_nhds.1 (ht x)
  have hs (i : Bool) : Tendsto (fun t : ℝ => z + t • tilt (F i) z l) (𝓝 0) (𝓝 z) := by
    simpa only [zero_smul,add_zero] using
      (show Continuous (fun t : ℝ => z + t • tilt (F i) z l) by fun_prop).continuousAt (x:=0)
        |>.tendsto
  cases i with
  | false =>
    exact projected_zero (P:=fun t : ℝ => Q (z + t • tilt (F false) z l))
      (D:=velocity Q (F false) z l) (fun x => velocity_deriv (hq x) (F false) l)
      ((hs false).eventually hp) (fun x => by simpa using (hb x).1) v
  | true =>
    apply neg_eq_zero.mp
    refine projected_zero (P:=fun t : ℝ => 1 - Q (z + t • tilt (F true) z l))
      (D:=fun x => -velocity Q (F true) z l x) ?_ ?_ ?_ v
    · intro x
      simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,zero_sub] using
        (hasDerivAt_const (0:ℝ) x).sub (velocity_deriv (hq x) (F true) l)
    · filter_upwards [(hs true).eventually hp] with t hw
      constructor
      · rw [sub_mul,one_mul,mul_sub,mul_one,hw.1,sub_self,sub_zero]
      · intro x y
        rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
          ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_left,
          inner_sub_right,hw.2]
    · intro x
      dsimp only
      rw [zero_smul,add_zero,map_neg,(hb x).2,neg_zero]

#print axioms projected_zero
#print axioms velocity_deriv
#print axioms separate_tilt
end ADM.Slice.Local.Slope
