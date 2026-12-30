import ModularTime.ConstantPhase

/-! Normalize a column by matching a single reference port. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}

def align (y : J → ℂ) (o : J) (z : J → ℂ) :=
  (y o * conj (z o)) • z

variable {y z : J → ℂ}

theorem small (m : z ∈ torus J) : ‖z‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (m i).le

theorem compact (J : Type*) [Fintype J] : IsCompact (torus J) := by
  have c : IsClosed (torus J) := by
    rw [torus,setOf_forall]
    exact isClosed_iInter (fun i => isClosed_eq (continuous_apply i).norm continuous_const)
  exact (isCompact_closedBall (0:J → ℂ) 1).of_isClosed_subset c
    (fun _ h => by simpa using small h)

omit [Fintype J] in
theorem align_at (m : z ∈ torus J) (y : J → ℂ) (o : J) : align y o z o = y o := by
  simp [align,mul_assoc,Complex.conj_mul',m o]

omit [Fintype J] in
theorem align_mem (a : y ∈ torus J) (m : z ∈ torus J) (o : J) :
    align y o z ∈ torus J := fun i => by simp [align,a o,m o,m i]

omit [Fintype J] in
theorem preserve {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (a : y ∈ torus J) (m : z ∈ torus J) (o : J) (L : (J → ℂ) →L[ℂ] X) :
    ‖L (align y o z)‖ = ‖L z‖ := by
  rw [align,map_smul,norm_smul,norm_mul,a o,Complex.norm_conj,m o,one_mul,one_mul]

theorem classify (c : cuts B F T) (h : rigidFamily F T) (o : J)
    (m : z ∈ torus J) (e : B z = 0) :
    ∃ i, align (line F T i) o z = line F T i := by
  obtain ⟨a,p⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ((c _).mp e)
  have r := h a ⟨1,fun j => by rw [p];exact m j⟩
  obtain ⟨i,l⟩ : ∃ i, a i ≠ 0 := by
    by_contra! w
    have v : z = 0 := by rw [← p];simp [w]
    have y := m o
    simp [v] at y
  rw [only _ _ r i l] at p
  refine ⟨i,?_⟩
  let b := line F T i o * conj (z o)
  have t : b * a i = 1 := by
    apply mul_right_cancel₀ (live F T i o)
    rw [mul_assoc,show a i*line F T i o = z o from congrFun p o, one_mul]
    exact align_at m (line F T i) o
  exact show b • z = _ by rw [← p,smul_smul,t,one_smul]

end
end ModularTime.Traces
