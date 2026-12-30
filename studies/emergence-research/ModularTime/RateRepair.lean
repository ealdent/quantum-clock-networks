import ModularTime.Precision

/-! Linear local rate for correcting each approximate return to an
exact ensemble with the prescribed weights, also allowing a slightly
different target mean due to additional readings. -/
namespace ModularTime.Resolution
open Set Metric Filter Topology
open scoped BigOperators
noncomputable section
variable {I W : Type*} [Fintype I] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {U : ℝ → W →L[ℝ] W} {A : W →L[ℝ] W} {w : I → ℝ} {x : I → W}

open scoped NNReal

theorem regular {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a : V} {F : V → Y} {D : V →L[ℝ] Y}
    (h : HasStrictFDerivAt F D a) (r : LinearMap.range D = ⊤) :
    ∃ k : ℝ, 0 < k ∧ ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 ≤ t → t ≤ b →
      SurjOn F (closedBall a t) (closedBall (F a) (k*t)) := by
  let d := D.nonlinearRightInverseOfSurjective r
  have hd : 0 < d.nnnorm := D.nonlinearRightInverseOfSurjective_nnnorm_pos r
  let c : ℝ≥0 := d.nnnorm⁻¹/2
  have p : 0 < c := by unfold c; positivity
  obtain ⟨s,e,f⟩ := h.approximates_deriv_on_nhds (Or.inr p)
  obtain ⟨b,l,u⟩ := Metric.nhds_basis_closedBall.mem_iff.mp e
  refine ⟨(d.nnnorm:ℝ)⁻¹-c,?_,b,l,fun t g j =>
    f.surjOn_closedBall_of_nonlinearRightInverse d g ((closedBall_subset_closedBall j).trans u)⟩
  unfold c
  rw [NNReal.coe_div,NNReal.coe_inv,NNReal.coe_ofNat]
  linarith [inv_pos.mpr (NNReal.coe_pos.mpr hd)]

theorem stable [CompleteSpace W] (h : Motion U A) (v : spanning A w x) :
    ∃ k : ℝ, 0 < k ∧ ∃ b : ℝ, 0 < b ∧ ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, 0 ≤ t → t ≤ b →
    ∀ z : I → W, dist z x ≤ k*t → ∀ m : W, dist m (mean w x) ≤ k*t →
    ∃ a : I → ℝ, ‖a‖ ≤ t ∧ dist (act U (a,z)) x ≤ L*t ∧ mean w (act U (a,z)) = m := by
  obtain ⟨D,f,g⟩ := balance_onto h.start h.derive v
  obtain ⟨k,p,b,l,onto⟩ := regular f g
  choose B der _ using component h.start h.derive x
  have actD : HasStrictFDerivAt (act U) (ContinuousLinearMap.pi B) (0,x) :=
    hasStrictFDerivAt_pi.mpr der
  obtain ⟨K,s,hs,lip⟩ := actD.exists_lipschitzOnWith
  obtain ⟨b',l',u⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨k,p,min b b',lt_min l l',K+1,by positivity,?_⟩
  intro t e tb z close m good
  have near : (m,z) ∈ closedBall (balance U w (0,x)) (k*t) := by
    simp only [mem_closedBall,balance,act_at h.start,Prod.dist_eq]
    exact max_le good close
  obtain ⟨⟨a,y⟩,small,eq⟩ := onto t e (le_min_iff.mp tb).1 near
  have r : y = z := congrArg Prod.snd eq
  subst y
  have q := lip.dist_le_mul _ (u (closedBall_subset_closedBall (le_min_iff.mp tb).2 small))
    _ (mem_of_mem_nhds hs)
  rw [act_at h.start] at q
  refine ⟨a,?_,q.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (mem_closedBall.mp small)
    dist_nonneg (by positivity)),congrArg Prod.fst eq⟩
  have a' := mem_closedBall.mp small
  simpa only [dist_zero_right] using (le_max_left _ _).trans
    (show max (dist a 0) (dist z x) ≤ t from a')

end
end ModularTime.Resolution
