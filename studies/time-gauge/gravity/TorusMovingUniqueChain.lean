import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Chain rule from weak directional readings alone -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set Asymptotics
open scoped Topology
set_option maxHeartbeats 700000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}
  {y : ℝ → E} {A : (E →L[ℝ] ℝ) → ℝ}

/-- Weak differentiability at one time bounds the full norm of the
difference quotients there. The derivative need not be represented by
a vector of the Banach space. -/
theorem weak_displacement
    (h : ∀ L : E →L[ℝ] ℝ, HasDerivAt (fun r => L (y r)) (A L) t) :
    (fun r => y r - y t) =O[𝓝 t] (fun r => r-t) := by
  by_contra hh
  have hbad (n : ℕ) : ∃ r : ℝ, dist r t < 1/((n:ℝ)+1) ∧
      (n:ℝ)*‖r-t‖ < ‖y r - y t‖ := by
    by_contra! hn
    apply hh
    refine isBigO_iff.mpr ⟨n,?_⟩
    filter_upwards [Metric.ball_mem_nhds t (show 0 < 1/((n:ℝ)+1) by positivity)] with r hr
    exact hn r (Metric.mem_ball.mp hr)
  choose x hx hgt using hbad
  have hx₀ (n : ℕ) : x n ≠ t := by
    intro e
    have hg := hgt n
    simp [e] at hg
  have ht : Tendsto x atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_iff_dist_tendsto_zero.mpr ?_,
      Eventually.of_forall hx₀⟩
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (hx n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let H := NormedSpace.inclusionInDoubleDualLi ℝ (E:=E)
  have hu (L : StrongDual ℝ E) : ∃ B, ∀ n, ‖H (slope y t (x n)) L‖ ≤ B := by
    have hl := (hasDerivAt_iff_tendsto_slope.mp (h L)).comp ht
    obtain ⟨B,hB⟩ := hl.norm.bddAbove_range
    refine ⟨B,fun n => ?_⟩
    change ‖L (slope y t (x n))‖ ≤ B
    rw [slope_def_module,map_smul,map_sub]
    exact hB ⟨n,rfl⟩
  obtain ⟨B,hB⟩ := banach_steinhaus (g:=fun n => H (slope y t (x n))) hu
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have hm := hB n
  rw [H.norm_map,slope_def_module,norm_smul,norm_inv,inv_mul_eq_div,
    div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hx₀ n)))] at hm
  exact (not_lt.mpr (hm.trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)))) (hgt n)

/-- An ordinary Fréchet differentiable detector can be tested by applying
the weak path equation to its linear differential at this point. -/
theorem weak_chain {F : E → ℝ} {D : E →L[ℝ] ℝ}
    (h : ∀ L : E →L[ℝ] ℝ, HasDerivAt (fun r => L (y r)) (A L) t)
    (hf : HasFDerivAt F D (y t)) : HasDerivAt (fun r => F (y r)) (A D) t := by
  have hb := weak_displacement h
  have ht : Tendsto y (𝓝 t) (𝓝 (y t)) := by
    have hz : Tendsto (fun r => r - t) (𝓝 t) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 t) (𝓝 t)).sub (tendsto_const_nhds (x:=t))
    simpa using (hb.trans_tendsto hz).add (tendsto_const_nhds (x:=y t))
  have h₀ := (hf.isLittleO.comp_tendsto ht).trans_isBigO hb
  refine hasDerivAt_iff_isLittleO.mpr
    ((h₀.add (hasDerivAt_iff_isLittleO.mp (h D))).congr ?_ (fun _ => rfl))
  intro r
  simp only [Function.comp_apply,map_sub]
  abel

#print axioms weak_displacement
#print axioms weak_chain

end ADM.Quantum.Motion.Moving
