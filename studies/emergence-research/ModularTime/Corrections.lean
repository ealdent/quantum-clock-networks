import ModularTime.Balance

/-! The adjustment can be as small as desired. A compactness lemma
makes the required approximate returns relatively dense. -/
namespace ModularTime.Resolution
open Set Metric Filter Topology
open scoped BigOperators
noncomputable section
variable {I W : Type*} [Fintype I] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {U : ℝ → W →L[ℝ] W} {A : W →L[ℝ] W} {w : I → ℝ} {x : I → W}

theorem repair [CompleteSpace W] (e : U 0 = 1) (d : HasStrictDerivAt U A 0)
    (v : spanning A w x) {ε : ℝ} (pos : 0 < ε) :
    ∃ η > 0, ∀ z : I → W, dist z x < η → ∃ a : I → ℝ, ‖a‖ < ε ∧
      dist (act U (a,z)) x < ε ∧ mean w (act U (a,z)) = mean w x := by
  have c : ContinuousAt (act U) (0,x) := continuousAt_pi.mpr fun i =>
    (component e d x i).choose_spec.1.continuousAt
  let B := {p : Input I W | ‖p.1‖ < ε ∧ dist (act U p) x < ε}
  have b : B ∈ 𝓝 (0,x) := by
    have f := tendsto_nhds.mp (continuousAt_fst (p := ((0:I → ℝ),x))).tendsto ε pos
    have k := tendsto_nhds.mp c.tendsto ε pos
    simp only [act_at e] at k
    simp only [dist_zero_right] at f
    exact f.and k
  have h := image_mem_map (m := balance U w) b
  rw [balance_open e d v] at h
  have j : Tendsto (fun z => (mean w x,z)) (𝓝 x) (𝓝 (mean w x,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨η,l,m⟩ := Metric.mem_nhds_iff.mp (j h)
  refine ⟨η,l,fun z hz => ?_⟩
  obtain ⟨⟨a,y⟩,⟨p,q⟩,u⟩ := m (Metric.mem_ball.mpr hz)
  have eq : y = z := congrArg Prod.snd u
  subst y
  exact ⟨a,p,q,congrArg Prod.fst u⟩

/-- Any isometric orbit with precompact image has a uniform waiting
bound for approximate returns. Its time group may be multidimensional. -/
theorem net {P V : Type*} [NormedAddCommGroup P] [PseudoMetricSpace V]
    (F : P → V) (h : TotallyBounded (range F))
    (r : ∀ t s, dist (F (t-s)) (F 0) = dist (F t) (F s)) {δ : ℝ} (p : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ∃ s, ‖s-t‖ ≤ C ∧ dist (F s) (F 0) < δ := by
  obtain ⟨u,g,l,k⟩ := Metric.finite_approx_of_totallyBounded h δ p
  obtain ⟨M,m⟩ := (l.image (fun z => ‖Function.invFun F z‖)).bddAbove
  refine ⟨max M 0,le_max_right _ _,fun t => ?_⟩
  obtain ⟨y,b⟩ := mem_iUnion.mp (k (mem_range_self t))
  obtain ⟨a,e⟩ := mem_iUnion.mp b
  refine ⟨t - Function.invFun F y,?_,?_⟩
  · rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact le_trans (m (mem_image_of_mem _ a)) (le_max_left _ _)
  rw [r,Function.invFun_eq (g a)]
  exact e

end
end ModularTime.Resolution
