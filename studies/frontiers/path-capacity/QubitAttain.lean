import Frontiers.path_capacity.extensions.QubitBound

/-! The average-fidelity bound is sharp at every admissible value.
One real, equally weighted pair suffices, including both extremes. -/
namespace PathQubit
open Real Matrix SignalInfo SignalRead Finset
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section

variable {n : ℕ} (R : Ensemble n (Fin 2))

theorem zero_arc (i : Fin n) : PathCode.angle R i i = 0 := by
  have h := unit_lift (R.ps i) (R.tr i)
  have e : lift (R.state i) ≠ 0 := by intro t; rw [t,norm_zero] at h; norm_num at h
  have t := InnerProductGeometry.angle_self e
  rw [arc] at t
  linarith

theorem same (i : Fin n) : root (R.state i) (R.state i) = 1 := by
  rw [← PathCode.cosine_angle,zero_arc,cos_zero]

theorem pair_value (T : Ensemble 2 (Fin 2)) :
    meanFidelity T PathCode.fair = (1 + cos (PathCode.cost T) ^ 2)/2 := by
  rw [PathCode.length_two,PathCode.cosine_angle]
  simp only [meanFidelity,pairs,Fin.sum_univ_two,PathCode.fair,same,
    root_symm (T.state 1) (T.state 0)]
  ring

theorem attain {f : ℝ} (h : f ∈ Set.Icc (1/2:ℝ) 1) :
    ∃ x : SignalLab.Vectors 2 2, ∃ u : SignalLab.Units x, (∀ i a, (x i a).im = 0) ∧
      meanFidelity (pureSignals u) PathCode.fair = f ∧
      (pureSignals u).chi PathCode.fair_pos = ent (2*(1-f)) := by
  let t := Real.sqrt (2*f-1)
  have a : 0 ≤ t := sqrt_nonneg _
  have b : t ≤ 1 := sqrt_le_one.mpr (by linarith [h.2])
  have c : t^2 = 2*f-1 := Real.sq_sqrt (by linarith [h.1])
  obtain ⟨x,u,r,l,v⟩ := PathCode.binary_attained (arccos_nonneg t)
    (Real.arccos_le_pi_div_two.mpr a)
  have d := Real.cos_arccos (show -1 ≤ t by linarith) b
  refine ⟨x,u,r,?_,?_⟩
  · rw [pair_value,l,d,c]; ring
  · rw [v,d,ent,rad,show 1-2*(1-f)=2*f-1 by ring]

end
end PathQubit
