import ModularTime.Corrections

/-! Exact means with fixed weights at finite resolution. The set of
compatible lists of elapsed times is relatively dense in ℝ^I. -/
namespace ModularTime.Resolution
open Set Metric Filter Topology
open scoped BigOperators
noncomputable section
variable {I W : Type*} [Fintype I] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {U : ℝ → W →L[ℝ] W} {A : W →L[ℝ] W} {w : I → ℝ} {x : I → W}

structure Motion (U : ℝ → W →L[ℝ] W) (A : W →L[ℝ] W) : Prop where
  start : U 0 = 1
  derive : HasStrictDerivAt U A 0
  step : ∀ t s z, U (t+s) z = U t (U s z)
  keep : ∀ t z, ‖U t z‖ = ‖z‖

theorem Motion.preserve (h : Motion U A) (a : I → ℝ) (z : I → W) :
    ‖act U (a,z)‖ = ‖z‖ := by
  have eq : ∀ r : ℝ, 0 ≤ r → (‖act U (a,z)‖ ≤ r ↔ ‖z‖ ≤ r) := by
    intro r hr
    simp only [pi_norm_le_iff_of_nonneg hr,act,h.keep]
  exact le_antisymm ((eq _ (norm_nonneg _)).mpr le_rfl) ((eq _ (norm_nonneg _)).mp le_rfl)

theorem Motion.returning [FiniteDimensional ℝ W] (h : Motion U A) (x : I → W)
    {δ : ℝ} (p : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : I → ℝ, ∃ s, ‖s-t‖ ≤ C ∧ dist (act U (s,x)) x < δ := by
  let F := fun s : I → ℝ => act U (s,x)
  have f : F 0 = x := act_at h.start _
  letI := FiniteDimensional.proper_real (I → W)
  have b : TotallyBounded (range F) := by
    apply (isCompact_closedBall (0 : I → W) ‖x‖).totallyBounded.subset
    rintro _ ⟨s,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (h.preserve s x).le
  have r (s t : I → ℝ) : dist (F (s-t)) (F 0) = dist (F s) (F t) := by
    rw [f,dist_eq_norm,dist_eq_norm,← h.preserve t (F (s-t)-x)]
    congr 1
    ext i
    simp [act,F,map_sub,← h.step]
  simpa only [f,F,act_at h.start] using net F b r p

/-- Every target schedule, including schedules with arbitrarily
different orders, admits a bounded adjustment making all readings
ε-close and restoring *exactly* the original weighted mean. -/
theorem arbitrary [FiniteDimensional ℝ W] (h : Motion U A) (v : spanning A w x)
    {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : I → ℝ, ∃ s : I → ℝ,
      ‖s-t‖ < K ∧ dist (act U (s,x)) x < ε ∧ mean w (act U (s,x)) = mean w x := by
  letI := FiniteDimensional.complete ℝ W
  obtain ⟨δ,l,g⟩ := repair h.start h.derive v p
  obtain ⟨C,n,j⟩ := h.returning x l
  refine ⟨ε+C,by positivity,fun t => ?_⟩
  obtain ⟨r,u,b⟩ := j t
  obtain ⟨a,e,k,q⟩ := g _ b
  have y : act U (a,act U (r,x)) = act U (a+r,x) := by
    ext i
    simp [act,h.step]
  rw [y] at k q
  refine ⟨a+r,?_,k,q⟩
  rw [add_sub_assoc]
  exact lt_of_le_of_lt (norm_add_le _ _) (add_lt_add_of_lt_of_le e u)

end
end ModularTime.Resolution
