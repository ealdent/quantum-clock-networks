import ModularTime.LocalPhase

/-! Global control of phase distance times a dual coefficient. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}
open Filter Topology

def distanceTo (F : Dates.Sites d → ℝ) (T : J → ℝ) (o : J)
    (i : Dates.Sites d) (z : J → ℂ) := ‖align (line F T i) o z-line F T i‖

theorem phase_bound (c : cuts B F T) (n : Squares.noSquares (hull F T))
    (h : closedUnderNeg F) (p : ∀ v, v-B v ∈ hull F T)
    (s : ∀ j, F j ≠ 0 → sharp F T j) {a : J → ℂ} (g : singles F T w a)
    (l : F w ≠ 0) (r : rigidFamily F T) (o : J) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ torus J, ∃ i, distanceTo F T o i z * ‖dot a z‖ ≤ C * ‖B z‖ := by
  have cont (i) : Continuous (distanceTo F T o i) := by unfold distanceTo align;fun_prop
  refine Stability.glue (compact J) (fun z C => ∃ i,
    distanceTo F T o i z*‖dot a z‖ ≤ C*‖B z‖) ?_ ?_
  · rintro z _ _ _ _ le ⟨i,b⟩
    exact ⟨i,b.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩
  intro z m
  by_cases ne : B z = 0
  · obtain ⟨i,v⟩ := classify c r o m ne
    obtain ⟨C,δ,e,u,k⟩ := local_phase c n h p s g l o i
    refine ⟨C,e,?_⟩
    have b : distanceTo F T o i z < δ := by simpa [distanceTo,v]
    have j : line F T i ∈ torus J := fun _ => radius _ _ _ _
    filter_upwards [self_mem_nhdsWithin,(cont i).continuousWithinAt.eventually
      (gt_mem_nhds b)] with y q t
    have e' := k _ (align_mem j q o) (align_at q _ _) t.le
    rw [preserve j q o B,preserve j q o (dot a)] at e'
    exact ⟨i,e'⟩
  let f := fun x => distanceTo F T o w x * ‖dot a x‖
  let C := (f z + 1)/‖B z‖
  have u := norm_pos_iff.mpr ne
  have cf : Continuous f := (cont w).mul (dot a).continuous.norm
  have b : f z < C*‖B z‖ := by unfold C;rw [div_mul_cancel₀ _ u.ne'];linarith
  refine ⟨C,by unfold C f distanceTo; positivity,?_⟩
  filter_upwards [cf.continuousWithinAt.eventually_lt
    (continuous_const.mul B.continuous.norm).continuousWithinAt b] with y q
  exact ⟨w,q.le⟩

end
end ModularTime.Traces
