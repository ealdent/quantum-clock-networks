import SplitKernel

/-! # A punctured family of two-point evaluations on the torus

The chart is the periodic cover. Distinctness is proved by a periodic
probe, so a translation by an entire period does not count as a split.
-/
noncomputable section
namespace TorusSpace
open Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 600000

def translate (d : Point) (f : R) : R :=
  ⟨fun x => eval (x+d) f, (smooth f).comp (contDiff_id.add contDiff_const), by
    intro i x
    dsimp only
    rw [add_right_comm]
    exact periodic f i (x+d)⟩

@[simp] theorem eval_translate (d x : Point) (f : R) :
    eval x (translate d f) = eval (x+d) f := rfl

@[simp] theorem translate_zero (f : R) : translate 0 f = f := by
  apply eval_ext
  intro x
  rw [eval_translate, add_zero]

def Distinct (x y : Point) : Prop := ∃ f : R, eval x f ≠ eval y f

theorem distinct_near :
    ∀ᶠ d : Point in 𝓝[≠] 0, ∀ x : Point, Distinct x (x+d) := by
  have small : ∀ᶠ d : Point in 𝓝 0, ∀ i, d i ∈ Set.Ioo (-Real.pi) Real.pi := by
    apply eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.eventually
      (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
  filter_upwards [small.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with d hd hn
  intro x
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show d ≠ 0 from hn)
  refine ⟨translate (-x) (sn i),?_⟩
  simp only [eval_translate, sn_eval, add_neg_cancel, add_right_comm x d (-x), zero_add,
    Pi.zero_apply, Real.sin_zero]
  exact Ne.symm (mt (Real.sin_eq_zero_iff_of_lt_of_lt (hd i).1 (hd i).2).mp hi)

theorem punctured_axis (i : Fin 3) :
    Tendsto (fun t : ℝ => t • axis i) (𝓝[≠] 0) (𝓝[≠] (0 : Point)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have hc : Continuous (fun t : ℝ => t • axis i) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h : t ≠ (0:ℝ) := ht
    show t • axis i ≠ (0:Point)
    intro e
    exact h (by simpa [axis] using congrFun e i)

/-- The three actual interval integrations on a compact period cell
preserve joint continuity in any parameter. -/
theorem continuous_avg {X : Type} [TopologicalSpace X] (f : X → R)
    (h : Continuous (fun p : X × Point => eval p.2 (f p.1))) :
    Continuous (fun t => avg (f t)) := by
  have hc : Continuous (fun p : (X × ℝ) × ℝ =>
      ∫ c in (0:ℝ)..2 * Real.pi, eval ![p.1.2,p.2,c] (f p.1.1)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    refine h.comp (f := fun y : ((X × ℝ) × ℝ) × ℝ => (y.1.1.1, ![y.1.1.2,y.1.2,y.2])) ?_
    apply Continuous.prodMk
    · fun_prop
    · apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
  have hb : Continuous (fun p : X × ℝ =>
      ∫ b in (0:ℝ)..2 * Real.pi, ∫ c in (0:ℝ)..2 * Real.pi,
        eval ![p.2,b,c] (f p.1)) :=
    by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      exact hc
  simp_rw [avg_apply]
  apply Continuous.div_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hb

#print axioms distinct_near
#print axioms punctured_axis
#print axioms continuous_avg
end TorusSpace
