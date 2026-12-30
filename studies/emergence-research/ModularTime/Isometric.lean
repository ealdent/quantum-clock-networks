import ModularTime.Precision

/-! For an isometric exponential orbit the velocity test reduces to
spanning by the vectors themselves on its non-stationary subspace. -/
namespace ModularTime.Resolution
open Set Metric Filter Topology
open scoped BigOperators
noncomputable section
variable {I W : Type*} [Fintype I] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {U : ℝ → W →L[ℝ] W} {A : W →L[ℝ] W} {w : I → ℝ} {x : I → W}

theorem exp_motion [CompleteSpace W] (A : W →L[ℝ] W)
    (keep : ∀ t : ℝ, ∀ z : W, ‖NormedSpace.exp ℝ (t • A) z‖ = ‖z‖) :
    Motion (fun t => NormedSpace.exp ℝ (t • A)) A where
  start := by simp [NormedSpace.exp_zero]
  derive := by simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using
    (hasStrictDerivAt_exp_smul_const A (0 : ℝ))
  step t s z := by
    rw [add_smul,NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left t).smul_right s)]
    rfl
  keep := keep

theorem enough (visible : Submodule.span ℝ (range x) = ⊤) (pos : ∀ i, w i ≠ 0)
    (onto : Function.Surjective A) : spanning A w x := by
  intro y
  obtain ⟨z,rfl⟩ := onto y
  obtain ⟨c,k⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (by rw [visible];trivial : z ∈ Submodule.span ℝ (range x))
  refine ⟨fun i => c i / w i,?_⟩
  rw [← k,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_smul,mul_div_cancel₀ _ (pos _)]

theorem date_swap [FiniteDimensional ℝ W] [CompleteSpace W]
    (A : W →L[ℝ] W) (keep : ∀ t : ℝ, ∀ z : W, ‖NormedSpace.exp ℝ (t • A) z‖ = ‖z‖)
    (onto : Function.Surjective A) (pos : ∀ i, w i ≠ 0)
    (visible : Submodule.span ℝ (range x) = ⊤)
    {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : I → ℝ, ∃ s : I → ℝ, ‖s-t‖ < K ∧
      dist (fun i => Time.reading A (x i) (s i)) x < ε ∧
      mean w (fun i => Time.reading A (x i) (s i)) = mean w x :=
  arbitrary (exp_motion A keep) (enough visible pos onto) p

end
end ModularTime.Resolution
