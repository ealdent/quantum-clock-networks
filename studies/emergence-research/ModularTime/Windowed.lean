import ModularTime.Certificate
import ModularTime.Outer

/-! Lipschitz recovery from a bounded window. The unknown competing
probability distribution is arbitrary and need not be atomic. The two
specified reference readings select the common origin and scale. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ} {J : Type*} [Fintype J]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {T : J → ℝ} {F : Sites d → ℝ}
  {i j w : Sites d} {o p q : J} {W : Set (J → ℝ)} {K : Set ℝ}

def stable (μ : Measure ℝ) (T : J → ℝ) (W : Set (J → ℝ)) (K : Set ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ S ∈ W, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
    (∀ᵐ x ∂ν, x ∈ K) → ‖S-T‖ ≤ C*‖kernel ν S-kernel μ T‖

theorem windowed (spectrum : range F = insert 0 μ.support)
    (h : rigidFamily F T) (a : anchor F T i j o p q)
    (shift : moving F T) (edge : sharp F T w) (nz : F w ≠ 0)
    (k : IsCompact K) (win : IsCompact W) (fix : ∀ s ∈ W, s o = T o ∧ s p = T p) :
    stable μ T W K := by
  obtain ⟨B,c⟩ := remove (hull F T)
  change cuts B F T at c
  obtain ⟨b,e⟩ := isolate_line h o w
  obtain ⟨L,l⟩ := drift_probe c edge nz (show T p-T o ≠ 0 from delay_ne a)
  let R := L.comp (probe B b)
  have pr (t : Sites d) : R (sample (T,F t)) = 0 := by
    change L (probe B b (sample (T,F t))) = 0
    rw [probe_apply,show B (vector (T,F t)) = 0 from c.on_line _,smul_zero,map_zero]
  have pq : penalty B (kernel μ T) = 0 := kills spectrum (penalty B)
    (fun t => (hidden B _).mpr (c.on_line t))
  have dv : Differentiable ℝ (fun z => B (vector z)) :=
    (B.restrictScalars ℝ).differentiable.comp (vector_smooth.differentiable (by norm_num))
  have outside (s) (hs : s ∈ W) (ne : s ≠ T) :
      ∃ D : Cloud J →L[ℝ] ℝ, 0 < D (kernel μ T) ∧
      ∀ x ∈ K, penalty B (sample (s,x)) = 0 → D (sample (s,x)) = 0 := by
    obtain ⟨D,r,v⟩ := excludes spectrum c h a (fix s hs).1 (fix s hs).2 ne
    exact ⟨D,r,fun x _ => v x⟩
  have z : ∃ C : ℝ, 0 < C ∧ ∀ s ∈ W, Stability.bound sample (kernel μ T) T K s C := by
    refine Stability.certificate (P := basisChange T o p) k win sample_smooth pq dv
      (cost B) outside (mass_pos spectrum nz e) (kills spectrum R pr)
      (fun s hs => keep_sites (fix s hs).1 (fix s hs).2) ?_
    intro x _ y
    obtain ⟨t,rfl⟩ := c.classify h a y
    exact ⟨pr t,detect_derivative c shift t,recover_derivative c e l t⟩
  obtain ⟨C,p,r⟩ := z
  refine ⟨C,p,fun S s ν _ hν => ?_⟩
  simpa only [mean_sample] using r S s ν hν (sample_ok ν S)

end
end ModularTime.Comparison
