import ModularTime.Sees

/-! Two fixed ports remove the arbitrary origin and scale. Any
different list then misses at least one of the true phase patterns. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ} {J : Type*} [Fintype J]
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {T S : J → ℝ}
  {F : Sites d → ℝ} {B : Projection J} {i j : Sites d} {o p q : J}

omit [Fintype J] in
theorem delay_ne (a : anchor F T i j o p q) : delay T o p ≠ 0 :=
  (mul_ne_zero_iff.mp (Unwrap.anchor a)).2

omit [Fintype J] in
theorem pattern {x : ℝ} {l : Sites d} {u : ℂ}
    (k : vector (S,x) = u • line F T l) (o t : J) :
    turn (x * delay S o t) = turn (F l * delay T o t) :=
  ratio (G := fun _ : Unit => x) (S := S) (k := ()) k o t

theorem cuts.classify (c : cuts B F T) (h : rigidFamily F T) (a : anchor F T i j o p q)
    {x : ℝ} (z : B (vector (T,x)) = 0) : x ∈ range F := by
  obtain ⟨l,u,f⟩ := c.cases_line h o z
  refine ⟨l,?_⟩
  have e := row a (u := F l * delay T o p) (v := F l * delay T o q)
    (by ring) (r := x * delay T o p) (s := x * delay T o q) (by ring)
    (phase_iff.mp (pattern f o p)) (phase_iff.mp (pattern f o q))
  exact mul_right_cancel₀ (delay_ne a) e.symm

omit [Fintype J] in
theorem missing (a : anchor F T i j o p q)
    (s₁ : S o = T o) (s₂ : S p = T p) (ns : S ≠ T) :
    ∃ l, F l ≠ 0 ∧ ∀ x : ℝ, ∀ u : ℂ, vector (S,x) ≠ u • line F T l := by
  by_contra! r
  have all (l : Sites d) : ∃ x : ℝ, ∀ t, turn (x * delay S o t) = turn (F l * delay T o t) := by
    by_cases z : F l = 0
    · exact ⟨0,by simp [z]⟩
    obtain ⟨x,u,h⟩ := r l z
    exact ⟨x,pattern h o⟩
  choose G g using all
  obtain ⟨b,bp,_,e⟩ := identify F G (delay T o) (delay S o) i j p q a g
  have one : b = 1 := by
    have v := (eq_div_iff bp).mp (e p)
    rw [show delay S o p = delay T o p by simp [delay,s₁,s₂]] at v
    exact mul_left_cancel₀ (delay_ne a) (v.trans (mul_one _).symm)
  apply ns
  funext t
  have y := e t
  rw [one,div_one,delay,delay,s₁] at y
  linarith

theorem excludes (spectrum : range F = insert 0 μ.support) (c : cuts B F T)
    (h : rigidFamily F T) (a : anchor F T i j o p q)
    (s₁ : S o = T o) (s₂ : S p = T p) (ns : S ≠ T) :
    ∃ D : Cloud J →L[ℝ] ℝ, 0 < D (kernel μ T) ∧
      ∀ x, penalty B (sample (S,x)) = 0 → D (sample (S,x)) = 0 := by
  obtain ⟨l,nz,no⟩ := missing a s₁ s₂ ns
  obtain ⟨v,g⟩ := isolate_line h o l
  refine ⟨strength v,mass_pos spectrum nz g,?_⟩
  intro x z
  obtain ⟨r,u,f⟩ := c.cases_line h o ((hidden _ _).mp z)
  have ne : r ≠ l := by rintro rfl;exact no x u f
  simp [strength_sample,f,g.2 r ne]

end
end ModularTime.Comparison
