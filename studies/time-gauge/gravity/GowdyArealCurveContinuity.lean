import GowdyArealCharge

/-! # Local continuity of the charge and of its first variation

Only joint continuity at points of the initial time slice is needed.
Compactness of a period supplies a common integrable bound.
-/
noncomputable section
namespace ADM.Gowdy.ArealCurve
open Cauchy Real Filter Set ArealCharge
open scoped ContDiff Topology ENat
set_option maxHeartbeats 780000
set_option maxRecDepth 2400

variable {d v e : Data}

open MeasureTheory

private theorem integral_at_zero (F : ℝ → ℝ → ℝ)
    (hc : ∀ t, Continuous (F t))
    (hj : ∀ x : ℝ, ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (0, x)) :
    ContinuousAt (fun t => ∫ x in 0..2*π, F t x) 0 := by
  let B := fun x => ‖F 0 x‖ + 1
  have hB : Continuous B := (hc 0).norm.add continuous_const
  let U := {z : ℝ × ℝ | ‖F z.1 z.2‖ < B z.2}
  have hu : ({(0:ℝ)} ×ˢ uIcc 0 (2*π)) ⊆ interior U := by
    rintro ⟨t,x⟩ ⟨ht, _⟩
    change t = 0 at ht
    subst t
    rw [mem_interior_iff_mem_nhds]
    exact (hj x).norm.eventually_lt (hB.comp continuous_snd).continuousAt
      (by change ‖F 0 x‖ < ‖F 0 x‖ + 1; linarith)
  obtain ⟨s, w, hs, _, h0, hw, hsw⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc isOpen_interior hu
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := F 0) B (Eventually.of_forall fun t => (hc t).aestronglyMeasurable)
    ?_ (hB.intervalIntegrable _ _) ?_
  · filter_upwards [hs.mem_nhds (h0 (mem_singleton (0:ℝ)))] with t ht
    refine Eventually.of_forall fun x hx => ?_
    have hmem : (t,x) ∈ U := interior_subset (hsw ⟨ht, hw (uIoc_subset_uIcc hx)⟩)
    exact le_of_lt hmem
  refine Eventually.of_forall fun x _ => ?_
  exact (hj x).comp_of_eq (continuousAt_id.prodMk (continuousAt_const (y := x))) rfl

variable {h : ℝ → Data}

theorem momentum_continuousAt
    (hp : ∀ x, ContinuousAt (fun z : ℝ × ℝ => (h z.1).p z.2) (0,x))
    (hx : ∀ x, ContinuousAt (fun z : ℝ × ℝ => deriv (h z.1).g z.2) (0,x)) :
    ContinuousAt (fun t => (h t).momentum) 0 :=
  integral_at_zero (fun t x => (h t).p x * deriv (h t).g x)
    (fun t => (h t).p1.continuous.mul ((h t).g2.continuous_deriv (by norm_num)))
    (fun x => (hp x).mul (hx x))

theorem polar_continuousAt (d : Data)
    (hp : ∀ x, ContinuousAt (fun z : ℝ × ℝ => (h z.1).p z.2) (0,x))
    (hx : ∀ x, ContinuousAt (fun z : ℝ × ℝ => deriv (h z.1).g z.2) (0,x)) :
    ContinuousAt (fun t => Data.polar d (h t)) 0 :=
  integral_at_zero (fun t x => d.p x * deriv (h t).g x + deriv d.g x * (h t).p x)
    (fun t => (d.p1.continuous.mul ((h t).g2.continuous_deriv (by norm_num))).add
      ((d.g2.continuous_deriv (by norm_num)).mul (h t).p1.continuous))
    (fun x => ((d.p1.continuous.comp continuous_snd).continuousAt.mul (hx x)).add
      (((d.g2.continuous_deriv (by norm_num)).comp continuous_snd).continuousAt.mul (hp x)))

#print axioms momentum_continuousAt
#print axioms polar_continuousAt

end ADM.Gowdy.ArealCurve
