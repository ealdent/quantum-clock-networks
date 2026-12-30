import ModularTime.Remote

/-! Stability of relative time with no upper bound on rival frequencies.
The estimate is simultaneous for all winding tests and tail costs
compatible with a single weight budget. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}
open Moments
variable {p q : J} {j : Dates.Sites d}
  {μ : Measure ℝ} [IsFiniteMeasure μ] {V : Set (J → ℝ)}
  {W : ℝ → ℝ} {M : ℝ}

def stable (μ : Measure ℝ) (T : J → ℝ) (o p : J) (V : Set (J → ℝ)) (W : ℝ → ℝ) (M : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ S ∈ V, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], budget W M ν →
    ∀ b θ : ℝ, 0 < b → b ≤ 1 → 0 ≤ θ → usable T o p W b θ →
      ‖S-T‖ ≤ C*(‖kernel ν S-kernel μ T‖/b+b*θ)

theorem deterministic (spectrum : range F = insert 0 μ.support)
    (h : rigidFamily F T) (a : Comparison.anchor F T i j o p q)
    (shift : moving F T) (edges : ∀ l, F l ≠ 0 → sharp F T l)
    (s : closedUnderNeg F) (zero : Squares.noSquares (hull F T)) (nz : F w ≠ 0)
    (win : IsCompact V) (fix : ∀ y ∈ V, y o = T o ∧ y p = T p)
    (mass : 0 < M) (weight : ∀ x, |x| ≤ W x) :
    stable μ T o p V W M := by
  obtain ⟨B,c,proj⟩ := projector (hull F T)
  change cuts B F T at c
  obtain ⟨b,e⟩ := isolate_line h o w
  obtain ⟨L,l⟩ := drift_probe c (edges w nz) nz (show T p-T o ≠ 0 from delay_ne a)
  let R := L.comp (probe B b)
  have pr (t : Dates.Sites d) : R (sample (T,F t)) = 0 := by
    change L (probe B b (sample (T,F t))) = 0
    rw [probe_apply,show B (vector (T,F t)) = 0 from c.on_line _,smul_zero,map_zero]
  have pq : penalty B (kernel μ T) = 0 := kills spectrum (penalty B)
    (fun t => (hidden B _).mpr (c.on_line t))
  have dv : Differentiable ℝ (fun z => B (vector z)) :=
    (B.restrictScalars ℝ).differentiable.comp (vector_smooth.differentiable (by norm_num))
  obtain ⟨D,t,r⟩ := phase_bound c zero s proj edges e nz h o
  have z : ∃ C : ℝ, 0 < C ∧ ∀ y ∈ V,
      conclusion sample (kernel μ T) T W M (usable T o p W) y C := by
    have pos (x : Port J) := (sq_nonneg _).trans (cost B x)
    refine Moments.inverse win sample_smooth.continuous unit_sample pq pos
      (fun y hy ne => excludes spectrum c h a (fix y hy).1 (fix y hy).2 ne)
      mass weight (mass_pos spectrum nz e) (kills spectrum R pr)
      (Moments.join unit_sample pos weight (remote (delay_ne a) weight L t r) ?_)
    intro K k
    refine Stability.compact_test (P := basisChange T o p) k win sample_smooth dv
      (cost B) (fun y hy => keep_sites (fix y hy).1 (fix y hy).2) ?_
    intro x _ v
    obtain ⟨l',rfl⟩ := c.classify h a v
    exact ⟨pr l',detect_derivative c shift l',recover_derivative c e l l'⟩
  obtain ⟨C,y,v⟩ := z
  refine ⟨C,y,fun S u ν _ m => ?_⟩
  simpa only [mean_sample] using v S u ν m (sample_ok ν S)

end
end ModularTime.Traces
