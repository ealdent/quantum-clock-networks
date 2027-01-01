import KernelTraceMean

/-! # Translation is uniformly small on the whole torus trace unit ball

Point evaluation has a finite dual norm. Translation makes that norm the
same at every point. A near maximizer of 2 f(0) - mass f remains near
maximal nearby, and the parallelogram law then controls the difference
of evaluations on *all* fields. No compact embedding theorem is needed.
-/
noncomputable section
namespace TorusSpace.KernelTrace
open Filter
open scoped Topology
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 200000

theorem mass_smul (c : ℝ) (f : R) : mass (c • f) = c^2 * mass f := by
  have h := mass_rotate c 0 f 0
  have a : mass 0 = 0 := by simp [mass]
  simpa only [neg_zero,zero_smul,smul_zero,add_zero,a,zero_pow (by decide : 2 ≠ 0)] using h

theorem mass_translate (x : Point) (f : R) : mass (translate x f) = mass f := by
  simp only [mass,partials_translate,sq,← translate_mul,avg_translate]

private def scores : Set ℝ := Set.range fun f : R => 2 * eval 0 f - mass f

private theorem scores_bound : BddAbove scores := by
  refine ⟨traceConstant,?_⟩
  rintro _ ⟨f,rfl⟩
  have h := point_bound f 0
  have e : (2 * eval 0 f)^2 ≤ (traceConstant + mass f)^2 := by
    nlinarith only [h,sq_nonneg (traceConstant - mass f)]
  have hp := le_of_sq_le_sq e (add_nonneg traceConstant_pos.le (mass_nonneg f))
  exact sub_le_iff_le_add.mpr hp

private theorem scores_le (x : Point) (f : R) :
    2 * eval x f - mass f ≤ sSup scores := by
  have h := le_csSup scores_bound (show 2 * eval 0 (translate x f) - mass (translate x f)
    ∈ scores from ⟨translate x f,rfl⟩)
  rwa [eval_translate,zero_add,mass_translate] at h

private theorem gap_bound {r : ℝ} (f : R) (x : Point)
    (h0 : sSup scores - r/4 < 2 * eval 0 f - mass f)
    (hx : sSup scores - r/4 < 2 * eval x f - mass f)
    (g : R) : (eval x g - eval 0 g)^2 ≤ r * mass g := by
  have h (c : ℝ) : c * (eval x g - eval 0 g) ≤ r/4 + c^2 * mass g := by
    have h₁ := scores_le x (f+c • g)
    have h₂ := scores_le 0 (f-c • g)
    have e := mass_add_sub f (c • g)
    rw [mass_smul] at e
    rw [map_add,map_smul,smul_eq_mul] at h₁
    rw [map_sub,map_smul,smul_eq_mul] at h₂
    linarith only [h₁,h₂,e,h0,hx]
  rcases (mass_nonneg g).eq_or_lt with hm|hm
  · have a (y : Point) : eval y g = 0 := by
      have k := point_bound g y
      rw [← hm,mul_zero] at k
      exact sq_eq_zero_iff.mp (le_antisymm k (sq_nonneg _))
    rw [a x,a 0,← hm]
    norm_num
  · have k := h ((eval x g - eval 0 g)/(2*mass g))
    field_simp at k
    nlinarith only [k]

theorem uniform_motion {r : ℝ} (hr : 0 < r) :
    ∀ᶠ d : Point in 𝓝 0, ∀ (g : R) (x : Point),
      (eval (x+d) g - eval x g)^2 ≤ r * mass g := by
  have hn : scores.Nonempty := Set.range_nonempty _
  obtain ⟨_,⟨f,rfl⟩,hf⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup scores) (by positivity : 0 < r/4))
  have h : Continuous (fun x => 2 * eval x f - mass f) :=
    (continuous_const.mul (smooth f).continuous).sub continuous_const
  filter_upwards [(h.continuousAt (x := 0)).eventually (lt_mem_nhds hf)] with d hd
  intro g x
  have e := gap_bound f d hf hd (translate x g)
  rwa [eval_translate,eval_translate,zero_add,add_comm d x,mass_translate] at e

#print axioms uniform_motion
end TorusSpace.KernelTrace
