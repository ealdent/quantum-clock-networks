import ModularTime.Probes

/-! Read the kernel at one desired line. At every other exact
phase line the test is zero. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ} {J : Type*} [Fintype J]
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {T S : J → ℝ}
  {F : Sites d → ℝ} {B : Projection J}

def cuts (B : Projection J) (F : Sites d → ℝ) (T : J → ℝ) :=
  ∀ v, B v = 0 ↔ v ∈ hull F T

def singles (F : Sites d → ℝ) (T : J → ℝ) (i : Sites d) (a : J → ℂ) :=
  dot a (line F T i) = 1 ∧ ∀ j, j ≠ i → dot a (line F T j) = 0

theorem isolate_line (h : rigidFamily F T) (o : J) (i : Sites d) :
    ∃ a : J → ℂ, singles F T i a := by
  obtain ⟨v,p,q⟩ := testLine h o i
  let w := (wave (F i) T v)⁻¹
  have t (l : Sites d) : dot (w • v) (line F T l) = w*wave (F l) T v := by
    simp [dot_apply,wave,line,mul_sum,mul_assoc]
  exact ⟨w • v,(t i).trans (inv_mul_cancel₀ p),
    fun l hl => by rw [t,q l hl,mul_zero]⟩

theorem mass_pos (spectrum : range F = insert 0 μ.support) {i : Sites d}
    (nz : F i ≠ 0) {a : J → ℂ} (h : singles F T i a) :
    0 < strength a (kernel μ T) := by
  have m : F i ∈ μ.support :=
    (mem_insert_iff.mp (spectrum ▸ mem_range_self i : F i ∈ insert 0 μ.support)).resolve_left nz
  by_contra! z
  rw [← mean_sample,← (strength a).integral_comp_comm (sample_ok μ T)] at z
  simp_rw [strength_sample] at z
  have iok := (strength a).integrable_comp (sample_ok μ T)
  simp_rw [strength_sample] at iok
  have eq := le_antisymm z (integral_nonneg (fun x => sq_nonneg _))
  have vanish := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) iok).mp eq
  have c : Continuous (fun x => ‖dot a (vector (T,x))‖^2) := by
    unfold vector turn phase
    fun_prop
  have y : {x | ‖dot a (vector (T,x))‖^2 = 0} ∈ ae μ := vanish
  have r : ‖dot a (line F T i)‖^2 = 0 :=
    Measure.support_subset_of_isClosed (isClosed_eq c continuous_const) y m
  simp [h.1] at r

theorem kills (spectrum : range F = insert 0 μ.support)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : Cloud J →L[ℝ] E) (h : ∀ i, D (sample (T,F i)) = 0) :
    D (kernel μ T) = 0 := by
  rw [← mean_sample,← D.integral_comp_comm (sample_ok μ T)]
  convert integral_congr_ae (g := fun _ => (0 : E)) (μ := μ) ?_ using 1
  · simp
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  obtain ⟨i,rfl⟩ := (show x ∈ range F by rw [spectrum];exact mem_insert_of_mem _ hx)
  exact h i

theorem cuts.on_line (c : cuts B F T) (i : Sites d) : B (line F T i) = 0 :=
  (c _).mpr (Submodule.subset_span (mem_range_self _))

theorem cuts.cases_line (c : cuts B F T) (h : rigidFamily F T) (o : J) {x : ℝ}
    (z : B (vector (S,x)) = 0) :
    ∃ i, ∃ u : ℂ, vector (S,x) = u • line F T i := by
  let G := fun _ : Unit => x
  have r : hull G S ≤ hull F T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,rfl⟩
    exact (c _).mp z
  exact h.extract o r ()

end
end ModularTime.Comparison
